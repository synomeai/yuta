"""宣言別の試作と通常の検査を同じ実行ファイルで比べる。時間は ms、最大常駐量は MiB。"""
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from incremental_bench import workloads


def measure(mode, paths):
    with tempfile.TemporaryFile(mode="w+", dir=".work") as log:
        start = time.monotonic_ns()
        p = subprocess.Popen([".lake/build/bin/unit-probe", mode, *paths],
                             stdout=log, stderr=log)
        _, status, usage = os.wait4(p.pid, 0)
        elapsed = (time.monotonic_ns() - start) / 1e6
        p.returncode = os.waitstatus_to_exitcode(status)
        log.seek(0)
        rss = usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024)
        return p.returncode, elapsed, rss, log.read()


def main():
    targets = ["independent1000", "chain1000", "spec1000", "Parser", "Codegen"]
    chosen = sys.argv[1:] or targets[:3]
    if chosen == ["--all"]:
        chosen = targets
    if set(chosen) - set(targets):
        raise SystemExit("指定できる例は " + ", ".join(targets))
    bad = False
    for name, series in workloads():
        if name not in chosen:
            continue
        with tempfile.TemporaryDirectory(dir=".work") as tmp:
            paths = []
            for i, text in enumerate(series[0][1]):
                path = Path(tmp) / f"p{i}.yuta"
                path.write_text(text)
                paths.append(path)
            rows = {"full": [], "units": []}
            for rep in range(3):
                for mode in (reversed(rows) if rep % 2 else rows):
                    code, ms, rss, log = measure(mode, paths)
                    rows[mode].append(ms)
                    bad |= code != 0
                    print(json.dumps([name, rep, mode, code, round(ms, 2),
                                      round(rss, 2), log], ensure_ascii=False), flush=True)
            ratio = statistics.median(rows["units"]) / statistics.median(rows["full"])
            bad |= ratio > 1.1
    return int(bad)


if __name__ == "__main__":
    sys.exit(main())
