import subprocess
import sys
import pytest
from scripts.performance import metrics, oracle, parse, run


@pytest.mark.parametrize("opcode,expected", [
    (0x80000063, ("conditional", 4, -4096)),
    (0x7e007fe3, ("conditional", 4, 4094)),
    (0xd001, ("conditional", 2, -256)),
    (0xeffd, ("conditional", 2, 254)),
    (0x00002063, ("other", 4, 0)),
    (0x8082, ("indirect", 2, 0)),
    (0x9002, ("other", 2, 0)),
    (0xa001, ("direct", 2, 0)),
])
def test_decode(opcode, expected):
    assert oracle.decode(opcode) == expected


def test_metrics_and_pairing():
    row = dict(cycles=800, instret=500, conditional=dict(total=100, predictions=100, direction_errors=20, next_pc_errors=19),
               redirects=dict(late_conditional_recovery=19, ordinary_conditional=0), oracle={"ANT":{"direction_errors":80}},
               recovery=dict(latency_sum=38,completed=19), discarded_responses=15, imem_requests=800,
               ifu_starvation_cycles=1, exu_stall_cycles=1)
    result = metrics.metrics(row)
    assert (result["cpi"],result["direction_accuracy"],result["direction_mpki"]) == (1.6,80,40)
    identity = dict(binary_sha256="a", elf_sha256="b",config="MAX",bus="AHB",roi_id="hot",seed=None,
                    imem_pattern="FFFFFFFF",dmem_pattern="FFFFFFFF",commit_trace_sha256="c",workload="demo")
    row.update(identity)
    paired = metrics.compare({**row,"cycles":1000},row)
    assert paired["speedup"] == 1.25
    assert paired["cycle_reduction"] == pytest.approx(20)
    with pytest.raises(ValueError):
        metrics.compare({**row,"seed":3},row)
    row["conditional"].update(predictions=0,direction_errors=0,next_pc_errors=0)
    assert metrics.metrics(row)["direction_accuracy"] is None


def test_direction_and_address_can_differ(tmp_path, monkeypatch):
    trace = tmp_path/"events"
    trace.write_text("R 0 00000004 1 0 00000008 1 1 00000008 0 00000000\n")
    monkeypatch.setattr(oracle,"load_text",lambda _: {4:0x263})
    counts = dict(instret=1,conditional=1,taken=0,direct=0,indirect=0,direction_errors=1,next_pc_errors=0)
    errors, _ = oracle.verify_trace(trace,None,"AT",counts)
    assert errors["AT"] == dict(direction_errors=1,next_pc_errors=0)


@pytest.mark.parametrize("valid,pred_taken,pred_pc", [(0, 0, 8), (1, 1, 8), (1, 0, 4), (1, 0, 8)])
def test_btfnt_forward_target_equals_fallthrough(tmp_path, monkeypatch, valid, pred_taken, pred_pc):
    trace = tmp_path/"events"
    trace.write_text(f"R 0 00000004 1 1 00000008 {valid} {pred_taken} {pred_pc:08x} 0 00000000\n")
    monkeypatch.setattr(oracle, "load_text", lambda _: {4: 0x263})
    counts = dict(instret=1, conditional=1, taken=1, direct=0, indirect=0, direction_errors=1, next_pc_errors=0)
    if (valid, pred_taken, pred_pc) == (1, 0, 8):
        errors, _ = oracle.verify_trace(trace, None, "BTFNT", counts)
        assert errors["BTFNT"] == dict(direction_errors=1, next_pc_errors=0)
    else:
        with pytest.raises(ValueError):
            oracle.verify_trace(trace, None, "BTFNT", counts)


def test_missing_or_failed_test():
    for result in ("","hello.hex OK __FAIL","hello.hex OK PASS\nhello.hex OK PASS"):
        with pytest.raises(ValueError):
            parse.parse_log("",result,["hello.hex"],"OFF")
    with pytest.raises(ValueError):
        parse.parse_log("PERF hello.hex 0", "hello.hex OK PASS",["hello.hex"],"OFF")
    with pytest.raises(ValueError):
        parse.validate_benchmark("coremark","Test passed")


def test_failed_process_and_watchdog(tmp_path):
    log = tmp_path/"process.log"
    with pytest.raises(subprocess.CalledProcessError):
        run.command([sys.executable,"-c","print('before failure'); raise SystemExit(3)"],log,10)
    assert "before failure" in log.read_text()
    with pytest.raises(subprocess.TimeoutExpired):
        run.command([sys.executable,"-c","import time; time.sleep(10)"],log,0.2)


def test_memory_matrix():
    assert len(run.matrix("memory",None)) == 43
    assert len(run.matrix("full",None)) == 1
