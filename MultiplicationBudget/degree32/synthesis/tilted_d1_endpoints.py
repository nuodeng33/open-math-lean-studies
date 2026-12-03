"""All 40 branches at each end of the tilted D1 horizontal parameter."""
import json
from pathlib import Path
from d1_endpoints import GROUPS,check


def verify():
    groups=list(GROUPS)
    groups[0]=("zero",1,(-1,-2,-1,-3,-1),2,6)
    data=json.loads(Path(__file__).with_name("tilted-d1-endpoints.json").read_text())
    check(slope=1,groups=groups,certificate=data)


if __name__=="__main__":
    verify()
