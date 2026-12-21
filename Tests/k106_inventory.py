"""Source inventory for K10.6. Count nonblank lines including comments, not imports' contents."""
from pathlib import Path


def report(label, paths):
    texts = [p.read_text() for p in sorted(paths)]
    assert texts
    print(label, len(texts), sum(bool(line.strip()) for t in texts for line in t.splitlines()),
          sum(len(t.encode()) for t in texts))


def inventory():
    print("group files nonblank bytes")
    for name in ("", "Completion", "Exchange", "Retry", "Buffer", "Self", "Zero"):
        report(name or "root", (Path("Examples") / name).glob("*.yuta"))
    for label, names in {
        "frontend": ["K10", "K10/Parser"],
        "completion": ["K10/Pilot", "K10/Routing"],
        "exchange": ["K10/Exchange"],
        "retry": ["K10/Retry", "K10/RetryHost", "K10/RetryDemo"],
        "storage": ["K10/Storage", "K10/StorageProviders", "K10/StorageDemo"],
        "migration": ["K10/Completion"],
        "buffer": ["K10/Buffer", "K10/BufferDemo"],
        "self": ["K10/Self"],
    }.items():
        report(label, [Path(n + ".lean") for n in names])


if __name__ == "__main__":
    inventory()
