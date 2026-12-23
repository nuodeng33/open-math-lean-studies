"""Extract proposed coordinates from the two fixed finite-field examples."""
import io
import hashlib
import json
import sys
from contextlib import redirect_stdout
from pathlib import Path

FILES = {
    "nil_pairs44_direct.py": "c998a9c136e764e9f8ebf65ec6910d52820e6dcb414c15769048a65945571372",
    "nil_secant44_direct.py": "e6e96d671c7dbcd3e07841d7907ee14934d749144f6660330e11d645c9cf7b22",
}


def extract(source):
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for name, digest in FILES.items():
        if hashlib.sha256((source/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected research source: {name}")
    sys.path.insert(0, str(source.resolve()))
    import nil_pairs44_direct as d
    proposed = {1583: [], 101: []}
    original = d.rank_test

    def save(vec, Z=None):
        item = {"point": [int(t) % d.d.p for t in vec]}
        if Z is not None:
            item["kernel"] = [int(t) % d.d.p for t in Z]
        proposed[d.d.p].append(item)
        return original(vec, Z)

    d.rank_test = save
    with redirect_stdout(io.StringIO()):
        d.five()
        d.joint()
    return proposed


if __name__ == "__main__":
    print(json.dumps(extract(Path(sys.argv[1])), separators=(",", ":")))
