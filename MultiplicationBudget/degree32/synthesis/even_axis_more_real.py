"""The 129 new real boxes are checked against the earlier 29 real boxes."""
import gzip
import json
from pathlib import Path

from flint import ctx
from even_axis_real_cert import DATA as ORIGINAL_REAL_BOXES
from even_axis_complex_cert import COORD_BITS, RADIUS_BITS, Equations

DATA = Path(__file__).with_name("even-axis-more-real-centres.json.gz")


def verify():
    ctx.prec = 320
    old = json.loads(ORIGINAL_REAL_BOXES.read_text(encoding="ascii"))
    with gzip.open(DATA, "rt", encoding="ascii") as stream:
        new = json.load(stream)
    assert len(old) == 29 and len(new) == 129
    radius = 1 << (COORD_BITS-RADIUS_BITS)
    equations = Equations()
    positive = 0
    for point in new:
        assert len(point) == 10
        assert all(max(abs(x-y) for x,y in zip(point,q)) > 2*radius for q in old)
        real_point = [(x,0) for x in point]
        equations.verify_point(real_point)
        n_value = equations.eval(real_point)[-1]
        assert n_value[1] == 0 and n_value[0] != 0
        positive += int(n_value[0] > 0)
        old.append(point)
    assert positive == 64
    print("129 new simple real angles; all boxes separate from the first 29. Signs: 64 positive, 65 negative.")


if __name__ == "__main__":
    verify()
