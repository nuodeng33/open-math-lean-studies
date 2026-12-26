"""Check that each browsable endpoint is exactly the source compiled in the limits run."""
from pathlib import Path
import re
import jobs

HERE = Path(__file__).resolve().parent
FRONT = HERE / "Endpoints"
BOOK = HERE.parent / "RemoteEvidence"
MODULES = ("Endpoint", "AnalyticWiring", "RealLimit", "AllLimits")
PREFIX = "MultiplicationBudget.BudgetAsymptotics.SegmentTransfer."
LIMITS = "8877e1852e37d8380fef5d75ae15ef79ceb0afc484ae255028ebd6625266b907"


def main():
    source = jobs.Source(jobs.inputs(), "limits")
    record = jobs.parse((BOOK / "Index.json").read_bytes())["limits"]
    jobs.require(record["receipt"] == LIMITS and record["claims"] == source.case["claims"], "limits identity")
    jobs.require({p.name for p in FRONT.iterdir()} == {s+".lean" for s in MODULES}, "endpoint files")
    selected = set()
    for name in MODULES:
        m = "SegmentTransfer." + name
        text = (FRONT / (name+".lean")).read_bytes()
        jobs.require(text == source.data(m), "different Lean source for " + m)
        for th in re.findall(r"(?m)^theorem (\w+)", text.decode("utf8")):
            selected.add(PREFIX + th)
    jobs.require(len(record["claims"]) == 9 and set(record["claims"]) <= selected, "endpoint names")
    print("All nine limit and construction endpoints match the compiled source archives.")


if __name__ == "__main__":
    main()
