# BTFNT с прогнозом прямых переходов

`BPU=BTFNT_JAL` включает раннюю выборку цели JAL, C.J и C.JAL на MAX/RV32IMC с AHB или AXI. Для интеграции RTL используйте `SCR1_CFG_RV32IMC_MAX` и `SCR1_BPU_MODE=3`. Условные ветви используют BTFNT. Цель JALR, C.JR и C.JALR вычисляет EXU по значению регистра.

Декодер выбирает смещение B, CB, J или CJ и передаёт его в общий сумматор адреса. IFU запрашивает новое слово при принятии инструкции, если цель отличается от последовательного адреса. В EXU прямой переход определяется по `jump_req` и `SCR1_SUM2_OP_PC_IMM`. Проверка прогноза управляет перенаправлением выборки. Запись адреса возврата, обновление архитектурного PC и приоритет прерываний обслуживает EXU.

## Запуск

Команды выполняются из корня репозитория с инициализированными подмодулями. Для сравнительных прогонов нужны Verilator, RISC-V GCC с newlib-nano и зависимости из `scripts/performance/requirements.txt`.

```sh
make run_verilator CFG=MAX BUS=AHB BPU=BTFNT_JAL TARGETS=branch_prediction
make test_bpu
python3 -m pytest -q scripts/performance/tests
python3 -m scripts.performance.run --suite full --modes pristine OFF AT BTFNT BTFNT_JAL --output results/bpu/btfnt-jal
python3 -m scripts.performance.run --suite memory --output results/bpu/btfnt-jal-memory
make run_verilator_wf CFG=MAX BUS=AHB BPU=BTFNT_JAL PERF_MONITOR=1 TRACE=0 TARGETS=branch_prediction SIM_BUILD_OPTS=--assert
```

Для нового сравнительного прогона укажите пустой выходной каталог. Манифест фиксирует версии инструментов и хеши общих ELF и HEX. Независимый декодер при завершении каждого прямого перехода сверяет цель, регистр назначения и адрес возврата по инструкции в ELF. Направленный участок `jumps` проверяет вложенные вызовы, оба размера адреса возврата и переход к следующей инструкции.

## Что видно в симуляции

В направленном тесте на MAX/AHB инструкция `jal ra, 0x290` с адреса `0x274` принята на фронте 702 пс. В BTFNT_JAL на этом же фронте шина принимает запрос слова `0x290`. На фронте 712 пс EXU записывает `0x278` в x1 и завершает инструкцию без повторного перенаправления. В BTFNT тот же запрос принимается на фронте 712 пс. Для `jal t1, 0x398` с адреса `0x394` цель совпадает с fallthrough. Прогноз действителен, очередь сохраняется, в x6 записывается `0x398`. [Сигналы BTFNT_JAL](../results/bpu/btfnt-jal-verification/BTFNT_JAL.csv) · [Сигналы BTFNT](../results/bpu/btfnt-jal-verification/BTFNT.csv)

## Измерения MAX/AHB

Такты относятся к измеряемому участку при штатной задержке памяти, Verilator 5.032. CoreMark выполняет одну итерацию, Dhrystone — 500. Последний столбец показывает отношение тактов BTFNT к тактам BTFNT_JAL.

| Нагрузка | Такты OFF | Такты BTFNT | Такты BTFNT_JAL | Верные цели JAL/C.J/C.JAL | Ускорение к BTFNT |
|---|---:|---:|---:|---:|---:|
| CoreMark | 475 994 | 469 862 | 465 955 | 3 907 / 3 907 | 1,0084× |
| Dhrystone | 119 560 | 121 063 | 120 062 | 1 001 / 1 001 | 1,0083× |
| Вложенные вызовы (`jumps`) | 44 | 44 | 39 | 4 / 4 | 1,1282× |

Условные ветви в BTFNT и BTFNT_JAL дали одинаковые результаты во всех измеренных участках. В CoreMark в каждом режиме было 10 807 ошибок направления, в Dhrystone — 1 501. Ранний прогноз сэкономил в этих программах по такту на прямой переход. В Dhrystone BTFNT_JAL всё же потребовал на 502 такта больше OFF. В этом участке OFF перенаправил выборку на 999 взятых условных ветвях, а BTFNT_JAL исправил 1 501 условный прогноз. Физический синтез и Fmax не измерялись. [Полный отчёт](../results/bpu/btfnt-jal/report.md) · [График эффекта JAL](../results/bpu/btfnt-jal/plots/15_jal_incremental.svg) · [Метрики](../results/bpu/btfnt-jal/metrics.csv)

С максимальной задержкой внешней IMEM у `branch_prediction` режимы BTFNT и BTFNT_JAL заняли одинаковое число тактов. При случайной задержке медиана парного ускорения к BTFNT составила 1,004× для IMEM и 1,029× для DMEM по 20 seed. Измеряемые участки CoreMark и Dhrystone расположены в TCM, поэтому внешняя задержка в этих опытах влияет на направленный тест. [Сравнение по каждому seed](../results/bpu/btfnt-jal-memory/comparisons.csv) · [График задержек](../results/bpu/btfnt-jal-memory/plots/14_memory_sensitivity.svg)

Все четыре режима прошли по 225 тестов на MAX/AHB и MAX/AXI. На каждом интерфейсе совпали 164 архитектурные и compliance-сигнатуры, а также трассы завершения в измеряемых участках CoreMark и Dhrystone. Для OFF, AT и BTFNT проверены такты и контрольные суммы завершённых инструкций против симуляторов ревизии `69615fb` на тех же 225 образах. Lint обоих синтезируемых верхних модулей во всех режимах завершился с одинаковыми предупреждениями. [Сводка проверок](../results/bpu/btfnt-jal-verification/checks.json)
