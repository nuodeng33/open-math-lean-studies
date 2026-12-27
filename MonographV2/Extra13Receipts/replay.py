"""Verify the thirteen ReviewB systems against the source graph and saved transcripts."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Extra13"))
import run13 as source

INDEX = "d62c739d1e09206013e3868f8d378bf833e4e466c6a9289c0af7ccbe1ea291ec"


def verify(index, raw, report):
    source.need(source.digest(index) == INDEX, "unrecognized source revision")
    pins = json.loads(index)
    source.need(source.digest(report) == pins["report"], "report hash")
    data = source.prepare(HERE.parents[1])
    source.check_map((source.HERE / "SourceMap.json").read_bytes(), data[2])
    result = source.check_record(data, raw, pins["receipt"])
    source.need(source.serialized(result) == report, "reconstructed report")
    source.need(result["systems"] == [str(n) for n in source.CASES], "system order")
    expected = [176, 1197, 710, 199, 8, 15]
    source.need([result[k] for k in ("modules", "declarations", "theorems", "commands",
                                    "audits", "kernels")] == expected, "counts")
    source.need(len(set(result["endpoints"])) == 15, "named proofs")
    return data, result


def read():
    return tuple((HERE / n).read_bytes() for n in ("Index.json", "Receipt.b64", "Report.json"))


if __name__ == "__main__":
    _, summary = verify(*read())
    print("13 systems, 15 endpoints, 176 modules and 1,197 declarations verified", summary["receipt"])
