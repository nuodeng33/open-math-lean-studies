"""Compare all coefficient derivatives to the evaluation derivatives in the pinned source."""
from hashlib import sha256
from pathlib import Path
import sys

from check import HERE, PRIME, evaluate, multiply, word

DIGEST = {
    "eight_flags.py": "e708cc9e3f9b4c874cfec6dbe3c8f01adf8f432e349397b9a43a8d7cbd905750",
    "synthesize.py": "5dc7ebbf4f6bfea003ae7b0d2007f5022ef86f8e0a45e4fb6fed2e9ec15debf9",
    "bellman.py": "cb0d5b94d149d0220eaf7270a6ba8f8d3b257d67dec5f1b09fbface4022a1b24",
    "eight-flags-replay.txt": "1d3d9cab2ad650f56f4c46c97840fdf40625976f6a57b08d1b40b476652a9fca",
}


def compare(ref):
    for f, h in DIGEST.items():
        assert sha256((ref/f).read_bytes().replace(b"\r\n",b"\n")).hexdigest() == h
    sys.path.insert(0, str(ref.resolve()))
    import eight_flags as reference

    assert reference.P == PRIME
    observed = []
    rank = reference.dp.rank

    def capture(rows, p):
        assert p == PRIME
        observed.append([row[:] for row in rows])
        return rank(rows, p)

    reference.dp.rank = capture
    total = 0
    raw = (ref/"eight-flags-replay.txt").read_text(encoding="ascii").splitlines()
    origin = [line.split() for line in raw[1:58] if line.split()[2] in ("lower", "direct")]
    local = (HERE/"paths.tsv").read_text(encoding="ascii").splitlines()
    assert len(origin) == len(local) == 32
    vandermonde = [[pow(i, j, PRIME) for j in range(57)] for i in range(57)]
    for line, record in zip(local, origin, strict=True):
        index, kind, *tokens = line.split()
        assert int(record[0]) == int(index) and record[1] == "0" and record[2] == kind
        assert ["1.1", "2.2", *record[3:]] == tokens
        path = tuple(map(word, tokens))
        assert reference.evaluate(path) == 57 and len(observed) == 1
        y, params, *_ = evaluate(int(index),path)
        jac = [[v.slope.get(i,0) % PRIME for i in range(len(params))] for v in y]
        assert multiply(vandermonde, jac) == observed.pop()
        total += 57*len(params)
    print("agreement for 32 complete matrices and",total,"derivative entries")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    compare(Path(sys.argv[1]))
