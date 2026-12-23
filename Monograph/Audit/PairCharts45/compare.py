"""Compare every derivative entry to the pinned direct interpolation calculation."""
from pathlib import Path
import json
import sys
from hashlib import sha256

from extract import FILES
from check import CUBIC, HERE


def run(source, record):
    for name, digest in FILES.items():
        if sha256((source/name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected research source: {name}")
    sys.path.insert(0, str(source.resolve()))
    import nil_pairs44_direct as q

    points = json.loads((HERE/"seeds.json").read_bytes())
    raw = record.read_bytes()
    assert sha256(raw).hexdigest() == "ee0ca275f9c24fd1f6148f12bbf60a860362ff1fc5dc8f9ff9c65193b4665674"
    tables = json.loads(raw)
    total = jets = 0
    for prime in ("1583", "101"):
        q.init(int(prime))
        assert q.wcols == CUBIC
        for item, rows in zip(points[prime], tables[prime], strict=True):
            z = item["point"]
            assert q.lifted(z) == rows["at"]
            direct = [list(r) for r in q.d.jac(q.lifted, z)]
            assert direct == rows["derivative"]
            total += sum(map(len, direct))
            kernel = item.get("kernel")
            if kernel:
                jet = q.kernel_second(z, kernel)
                assert list(map(int, jet)) == rows["second_coefficient"]
                jets += len(jet)
            det, shape, normal = q.rank_test(z, kernel)
            assert det == rows["determinant"]
            assert [list(map(int, r)) for r in shape.tolist()] == rows["shape"]
            assert list(map(int, normal)) == rows["normal"]
    assert (total, jets) == (28509, 129)
    print(total, "first derivatives and", jets, "second coefficients agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    run(Path(sys.argv[1]), Path(sys.argv[2]))
