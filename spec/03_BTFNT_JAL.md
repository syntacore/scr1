# SCR1 — реализация BTFNT_JAL

## 1. Цель

Расширить BTFNT ранним вычислением адресов прямых безусловных переходов. Условные ветви должны сохранять ровно прежнюю политику. Использовать общий декодер, PC tracker, metadata и recovery из `01_ALWAYS_TAKEN.md` и `02_BTFNT.md`. Это третий режим, а не независимый блок. Не добавлять JALR prediction, RAS или BTB.

## 2. Поддерживаемые инструкции

| Инструкция | Прогноз | Target | Link |
|---|---|---|---|
| JAL | Taken | PC + J-imm | rd ← PC+4 (x0 игнорируется) |
| C.J | Taken | PC + CJ-imm | нет |
| C.JAL (RV32C) | Taken | PC + CJ-imm | x1 ← PC+2 |
| JALR/C.JR/C.JALR | отсутствует | вычисляет EXU | штатно |
| B-type/CB-type | BTFNT | как в 02 | нет |

JAL opcode `1101111`, J-imm = `{instr[31],instr[19:12],instr[20],instr[30:21],1'b0}` (21 бит, sign extend). C.J/C.JAL: quadrant `01`, funct3 `101`/`001` соответственно (C.JAL только RV32), CJ-imm = `{instr[12],instr[8],instr[10:9],instr[6],instr[7],instr[2],instr[11],instr[5:3],1'b0}` (12 бит, sign extend). Поддержка RVC зависит от конфигурации. Не распознавать JALR по сходству мнемоник. Target вычислять по модулю 2^32; при запрещённом выравнивании не предсказывать, оставить trap EXU. Fetch error/invalid/illegal — valid=0.

## 3. Изменения RTL по шагам

1. Добавить BTFNT_JAL в общий параметр политики и ключ сборки. Сохранить OFF, AT, BTFNT. Определить `is_direct_jump` в predecoder; разделить классы условных и прямых безусловных переходов. Не дублировать сумматор PC+offset без необходимости: выбрать offset через mux, проверить timing.
2. Для легального direct jump в этом режиме выставлять pred_valid=1, pred_taken=1, pred_next_pc=target. Для conditional — без изменений BTFNT. Для остальных — valid=0. Добавить тип предсказания или получить его в EXU из архитектурного декодера; не смешивать статистику классов.
3. IFU использует прежний handshake раннего redirect, только на принятой инструкции. При target=fallthrough не очищать очередь без необходимости. При одновременном старшем redirect подавить прогноз. Debug program buffer не предсказывать.
4. EXU должен отличать прямой jump от косвенного. Проверить декодирование `jump_req` и поле, обозначающее источник target/тип команды. Если явного различия нет, добавить корректный признак, передаваемый вместе с decoded command. Не считать любой `jump_req` прямым переходом. Сравнить predicted next PC с архитектурным `jb_new_pc` при завершении без исключения. Подавить только поздний redirect правильного прямого перехода, не отменять запись link, обновление PC или retirement. При ошибке корректировать адрес штатным путём. Для indirect jump всегда сохранять исходную логику.
5. Проверить priority reset/trap/IRQ/debug/MRET/FENCE.I, обработку stale fetch и очередей; эти механизмы уже общие. Не разрешать запись link из BPU: predecode не исполняет инструкцию.
6. Прогнать все четыре режима, повторить полный набор экспериментов. Измерить отдельно эффект BTFNT_JAL против BTFNT, а не только против OFF.

## 4. Тесты

| Сценарий | Критерий |
|---|---|
| JAL x0 forward/backward | target корректен, запись x0 отсутствует |
| JAL x1, JAL другой rd | link = исходный PC+4 |
| C.J, C.JAL | target по CJ, link C.JAL = PC+2 |
| Граничные J-imm −1048576/+1048574, CJ −2048/+2046 | точная sign extension |
| PC wrap, target mod4=2 с RVC | корректная адресация |
| JAL target=fallthrough | без лишнего redirect, link корректен |
| JALR/C.JR/C.JALR и обычный возврат | исходный механизм, pred_valid=0 |
| JAL followed by branch, branch followed by JAL | корректные metadata и PC |
| Вызов/возврат, вложенные вызовы | архитектурный результат и link корректны |
| Ошибка IMEM, IRQ, debug, stop, simultaneous redirect | исходный приоритет, нет wrong-path commit |

Directed unit-тест проверяет immediate и выходы predecoder; RTL-тест — запросы памяти, выполнение и результат. В RV32 без C проверить исключение misaligned target, если заявлена поддержка такой конфигурации; иначе явно исключить её из области приёмки. Не создавать бесконечные loops без watchdog. Проверить wrong-path store, GPR/CSR write и исключение, как в 01.

## 5. Метрики и критерии оценки

Разделить условные и прямые переходы. Для прямых легальных завершённых jumps ожидается 100% точность next PC при полном покрытии, но не гарантируется отсутствие других redirect или stalls. Для условных accuracy/MPKI BTFNT_JAL должны совпасть с BTFNT при одинаковом потоке и eligible subset. Если нет — исследовать расхождение, не скрывать его объединением метрик.

Обязательные сравнительные показатели: cycles, CPI, speedup относительно OFF и BTFNT, conditional accuracy/MPKI, direct-jump coverage/next-PC accuracy, поздние branch/jump redirects по классам, recovery cycles, IMEM requests. Для сравнения общей точности применять одинаковые классы и знаменатели; объединённая точность с JAL не заменяет conditional accuracy. Если выполнен синтез — area, Fmax и speedup с учётом частоты для всех четырёх вариантов.

## 6. Приёмка

- Все штатные применимые тесты и directed tests проходят во всех режимах, commit/signature совпадают.
- На тестах JAL/C.J/C.JAL правильно вычисляются target и link; JALR не предсказывается. Корректное предсказание не вызывает лишнего позднего redirect.
- Фактические запросы target стартуют раньше EXU resolve на подходящих тестах; это подтверждается waveform. Нет новых архитектурных эффектов неверного пути.
- BTFNT conditional oracle остаётся тем же; direct-jump oracle проверен отдельно. Графики сравнивают OFF, AT, BTFNT, BTFNT_JAL и выделяют инкрементальный эффект JAL.
- Порог ускорения заранее не гарантировать; при отрицательном результате описать причины (задержка памяти, ранний flush, критический путь).

Источники: [SCR1 EXU](https://github.com/syntacore/scr1/blob/master/src/core/pipeline/scr1_pipe_exu.sv), [SCR1 IDU](https://github.com/syntacore/scr1/blob/master/src/core/pipeline/scr1_pipe_idu.sv), [RISC-V ISA](https://github.com/riscv/riscv-isa-manual). Это спецификация разработки, не готовая верифицированная реализация.
