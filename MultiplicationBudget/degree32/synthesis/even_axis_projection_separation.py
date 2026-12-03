"""Compare all ten coordinates of the previously certified 714 boxes."""
import gzip
import json
import re
from pathlib import Path

ROOT=Path(__file__).parent


def read(name):
    raw=(ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith(".gz") else raw)


def centers():
    real=read("even-axis-real-centres.json")+read("even-axis-more-real-centres.json.gz")
    complex_points=read("even-axis-complex-centres.json.gz")
    return [[(x,0) for x in point] for point in real]+complex_points+[
        [(x,-y) for x,y in pt] for pt in complex_points]


def projections(points,j):
    return sorted(p[j][0]+p[j][1] for p in points)


def main():
    pts=centers()
    assert len(pts)==714 and all(len(p)==10 for p in pts)
    # Each coordinate projection has operator norm at most one in the
    # complex l1 norm. Both centres and the radius are in 2^-192 units.
    min_gaps=[]
    for j in range(10):
        values=projections(pts,j)
        gap=min(b-a for a,b in zip(values,values[1:]))
        assert gap > (1<<156)+2*(1<<80)
        min_gaps.append(gap.bit_length()-192)
    assert min_gaps==[-28,-21,-18,-24,-34,-13,-18,-19,-19,-19]
    data=(ROOT/"AngularProjectionSeparation.lean").read_text(encoding="utf-8")
    entries=data.split("-- BEGIN CENTRES",1)[1].split("-- END CENTRES",1)[0]
    assert list(map(int,re.findall(r"-?[0-9]+",entries)))==projections(pts,3)
    print("714 roots differ in every one of the ten coordinates; the a-centres agree with the kernel input.")


if __name__=="__main__":
    main()
