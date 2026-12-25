"""Check a selection of parts with `yuta check`, through a temporary .yutap file."""
from pathlib import Path
from subprocess import run
from tempfile import NamedTemporaryFile

YUTA = Path(__file__).resolve().parents[1] / ".lake/build/bin/yuta-old"


def check(target, files, providers=(), source=None, chosen=(), cwd=".", timeout=60):
    """`source` names the Spec that the providers may assume; `chosen` implements it."""
    lines = [f"source {Path(cwd, f).resolve()}" for f in files]
    lines.append(" ".join(["target", target, *providers]))
    if source:
        lines.append(" ".join(["from", source, *chosen]))
    with NamedTemporaryFile("w", suffix=".yutap") as project:
        project.write("\n".join(lines) + "\n")
        project.flush()
        out = run([YUTA, "check", project.name], cwd=cwd, text=True,
                  capture_output=True, timeout=timeout)
        # The same selection must give the same message on every call.
        out.stderr = out.stderr.replace(project.name, "project")
        return out
