"""Recheck window proposals as files alongside the unmodified Spec."""
from search import HERE, yuta


def examples():
    for name in ("Settings", "Policy"):
        spec = HERE / name / "Spec.yuta"
        code, out = yuta("fill", spec)
        assert code == 0 and "inside window class" in out, out
        assert yuta(spec, "$0", texts=[out]) == (0, "checked"), out
        if name == "Settings":
            assert "State(Got, Got, Got, Got, Got, Got)" in out
            assert out.count("  law ") == 9 and "not decided" not in out
        else:
            assert out.count("not decided by the laws") == 1
            assert "Both, Take" in out and "chose First" in out
            assert "State(Free)" in out and "=> First;" in out


if __name__ == "__main__":
    examples()
    print("Settings and Policy checked")
