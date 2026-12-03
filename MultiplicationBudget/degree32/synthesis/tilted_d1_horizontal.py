"""The tilted horizontal D1 cover still has exactly 40 simple sheets."""
import json
from pathlib import Path
from d1_native_rur import check
from d1_horizontal_boundary import main as excess_at_infinity
from d1_horizontal_upper import main as mixed_bound


def verify():
    path=Path(__file__).with_name("tilted-d1-horizontal-40.json")
    check(horizontal=True,certificate=json.loads(path.read_text()),slope=1,expected_count=40)
    mixed_bound(slope=1)
    excess_at_infinity(slope=1)


if __name__=="__main__":
    verify()
