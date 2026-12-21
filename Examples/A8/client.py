"""Independent consumer of the public edit command. No storage or generator imports."""
import argparse
from subprocess import run


def edit(service, package, path, ticket, cells, action, value):
    # On missing/invalid acknowledgement, stop. Never guess the next generation.
    p = run([service, "run", package, path, *map(str, ticket), action, str(value)],
            text=True, capture_output=True, timeout=30)
    if p.returncode:
        raise RuntimeError(p.stderr.strip())
    w, k, g = ticket
    left, right = cells
    if action == "deny":
        expected = f"denied spare={value} store-v1 {w} {k} {g} {left} {right}"
    else:
        expected = f"granted spare={left} store-v1 {w} {k} {g+1} {value} {right}"
    if p.stdout != expected + "\n":
        raise RuntimeError("unexpected reply; resolve outcome before another request")
    print(expected, flush=True)
    return int(p.stdout.split()[1].split("=")[1])


def main():
    parser = argparse.ArgumentParser(description="Retry one refused write using the returned byte")
    for name in ("service", "package", "path"):
        parser.add_argument(name)
    for name in ("world", "key", "generation", "left", "right", "value"):
        parser.add_argument(name, type=int)
    a = parser.parse_args()
    args = (a.service, a.package, a.path, (a.world,a.key,a.generation), (a.left,a.right))
    returned = edit(*args, "deny", a.value)
    edit(*args, "grant", returned)


if __name__ == "__main__":
    main()
