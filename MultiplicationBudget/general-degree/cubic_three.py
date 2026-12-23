"""The first two and last lower cubic slots of the normalized limit."""

from argparse import ArgumentParser
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from cubic_pairs import second
from nil_grades import examine


def cells(n):
    coords = (n - 9, n - 13, 3)
    by_face = defaultdict(list)
    G = 1 << 18
    lines = Path(__file__).with_name(f"cubic-three{n}.txt").read_text(encoding="ascii")
    for line in lines.splitlines():
        face, i, j, w, *x = map(int, line.split())
        assert abs(face) in coords and len(x) == n - 7 and x[5] == 0
        assert max(map(abs, x)) < 2**70
        assert w > 0 and w & (w - 1) == 0
        assert all(-G <= a <= G - w and (a + G) % w == 0 for a in (i, j))
        by_face[face].append((i, j, w, x))
    assert set(by_face) == {sign * i for i in coords for sign in (-1, 1)}
    data = []
    for z in sorted(by_face):
        area = 0
        seen = set()
        for i, j, w, x in sorted(by_face[z], key=lambda t: -t[2]):
            t = w
            while t <= 2 * G:
                assert ((i + G) // t * t - G, (j + G) // t * t - G, t) not in seen
                t *= 2
            area += w * w
            seen.add((i, j, w))
            data.append((coords, z, [i, j], w, x))
        assert area == 4 * G**2
        print(n, "fixed slot", z, "closed squares", len(seen), flush=True)
    print("total", len(data), flush=True)
    return data


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = ArgumentParser()
    ap.add_argument("n", type=int, choices=[32, 44])
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--only", choices=["fixed", "arbitrary"])
    args = ap.parse_args()
    data = cells(args.n)
    if args.only != "arbitrary":
        second(args.n, data, True)
    if args.only != "fixed":
        peak = steps = 0
        with ProcessPoolExecutor(args.jobs) as pool:
            for i, (it, ratio) in enumerate(pool.map(examine, data, chunksize=3), 1):
                steps = max(steps, it)
                peak = max(peak, ratio)
                if i % 2000 == 0:
                    print(i, "checked", flush=True)
        print(
            "arbitrary precision max steps",
            steps,
            "ratio per 100 million at most",
            peak,
        )
    print("PASS")


if __name__ == "__main__":
    main()
