"""Check 924 true linear poles for the tilted pencil on the original 31-coordinate map."""
import gzip
import json
from pathlib import Path
from d1_native_rur import check


def verify():
    with gzip.open(Path(__file__).with_name("tilted-d1-native-924.json.gz"),"rt",encoding="ascii") as stream:
        data=json.load(stream)
    check(certificate=data,slope=1,expected_count=924)


if __name__=="__main__":
    verify()
