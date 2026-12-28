"""Check the saved evidence for all integrated packets from any directory."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PACKETS = (ROOT / "EditionOne", ROOT / "EditionReplayReceipts", ROOT / "SevenRecord", ROOT / "SourceGuide", ROOT / "FirstChapter", ROOT / "FixedAReceipts", ROOT / "PairNorms", ROOT / "RollingReceipts", ROOT / "TransferIndex", ROOT / "ExtraIndex", ROOT / "Extra13Receipts", ROOT / "FiniteRegister", ROOT / "Finite", ROOT / "Shift", ROOT / "Chapter03", ROOT / "Short193Receipts", ROOT / "TiedBigReceipts", ROOT / "Compact019Receipts", ROOT / "Octic185Receipts", ROOT / "Octic185BridgeReceipts", ROOT / "TiedConclusionReceipts", ROOT / "Chapter04", ROOT / "PlaneKernelReceipts", ROOT / "SectionKernelReceipts", ROOT / "EulerReceipts", ROOT / "OrderedAssemblyReceipts", ROOT / "FirstKernelReceipts", ROOT / "SecondMassReceipts", ROOT / "SecondAssemblyReceipts", ROOT / "OrderedConclusionReceipts", ROOT / "NineKernelReceipts", ROOT / "PrefixKernelReceipts", ROOT / "OrbitSources", ROOT / "OrbitKernelReceipts", ROOT / "OriginalTenKernelReceipts", ROOT / "ClosingKernelReceipts", ROOT / "MarkKernelReceipts", ROOT / "SignKernelReceipts", ROOT / "FiberKernelReceipts", ROOT / "OrdinaryKernelReceipts", ROOT / "FamilyKernelReceipts", ROOT / "GuardKernelReceipts", ROOT / "AlternateKernelReceipts", ROOT / "StatementIndex", ROOT / "AxisCaseReceipts", ROOT / "FixedLineReceipts", ROOT / "Chapter06", ROOT / "Chapter06" / "CubicFree", ROOT / "Chapter10", ROOT / "PhysicalKernelReceipts", ROOT / "PhysicalConclusionReceipts", ROOT / "PhysicalSupplementReceipts", ROOT / "PhysicalTables", ROOT)


def verify_printed_sources(folder):
    names = ("src/PrintedDense/Table.lean", "src/SegmentTransfer/PrintedTable.lean")
    plan = json.loads((folder / "plan.json").read_text(encoding="utf-8"))
    with zipfile.ZipFile(folder / "support.zip") as archive:
        for name in names:
            module = name[4:-5].replace("/", ".")
            expected = plan["sources"][module]["source"]
            data = (folder / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != expected or archive.read(name) != data:
                raise ValueError("printed proof differs from the audited module " + module)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true", help="also exercise rejection of invalid evidence")
    args = p.parse_args()
    for path in PACKETS:
        for script in (["replay.py", "test_replay.py"] if args.test else ["replay.py"]):
            print(f"Running {(path / script).relative_to(ROOT)}", flush=True)
            subprocess.run([sys.executable, "-B", str(path / script)], cwd=path, check=True)
    direct = ROOT / "Direct019"
    print("Checking the direct candidate sources for 019", flush=True)
    subprocess.run([sys.executable, "-B", str(direct / "replay.py")], cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(direct / "test_replay.py")], cwd=ROOT, check=True)
    compact = ROOT / "Compact019"
    print("Checking the compact source plan for 019", flush=True)
    subprocess.run([sys.executable, "-B", str(compact / "replay.py")], cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(compact / "test_replay.py")], cwd=ROOT, check=True)
    chart019 = ROOT / "Branches019"
    print("Checking the three restricted systems of 019 and verified cases", flush=True)
    for case in ("axis", "singular", "zerof"):
        subprocess.run([sys.executable, "-B", str(chart019 / "replay.py"), "--case", case],
                       cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "Branches019Receipts/replay.py")],
                   cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(chart019 / "test_replay.py")],
                       cwd=ROOT, check=True)
    links = ROOT / "LinkedEnds"
    print("Checking original-equation input maps for systems 177 and 193", flush=True)
    for case in ("177", "193"):
        subprocess.run([sys.executable, "-B", str(links / "jobs.py"), "--case", case],
                       cwd=links, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(links / "test_jobs.py")], cwd=links, check=True)
    finitejobs = ROOT / "FiniteJobs"
    print("Checking Chapter 3 candidate inputs", flush=True)
    subprocess.run([sys.executable, "-B", str(finitejobs / "jobs.py")], cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(finitejobs / "test_jobs.py")], cwd=ROOT, check=True)
    print("Checking Chapter 3 independent finite-field receipts", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "FiniteReceipts/replay.py")],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "WideReceipts/replay.py")],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "LargeReceipts/replay.py")],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "SplitReceipts/replay.py")],
                   cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(ROOT / "SplitReceipts/test_replay.py")],
                       cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "LinkedReceipts/replay.py"),
                    *(["--test"] if args.test else [])], cwd=ROOT, check=True)
    for k in ("1", "6"):
        print(f"Checking Chapter 5 printed Jacobian input {k}", flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT / "Chapter05/PrintedJ/jobs.py"),
                        "--case", k], cwd=ROOT, check=True)
    print("Checking archived Jacobian builds", flush=True)
    printed = ROOT / "Chapter05/PrintedJ"
    subprocess.run([sys.executable, "-B", str(printed / "verify_closure.py")], cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(printed / "test_baseline.py")], cwd=ROOT, check=True)
    print("Checking Chapter 5 returned kernel transcripts", flush=True)
    remote = ROOT / "Chapter05/RemoteEvidence"
    subprocess.run([sys.executable, "-B", str(remote / "replay.py")], cwd=remote, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "Chapter05/Transfer/check_endpoints.py")],
                   cwd=ROOT, check=True)
    printed_table = ROOT / "Chapter05/PrintedTable"
    print("Checking the full printed table inputs", flush=True)
    verify_printed_sources(printed_table)
    subprocess.run([sys.executable, "-B", str(printed_table / "jobs.py"), "--case", "table"],
                   cwd=printed_table, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(printed_table / "test_inputs.py")],
                       cwd=printed_table, check=True)
    index = ROOT / "Chapter05/Published"
    print("Checking Chapter 5 first edition index", flush=True)
    subprocess.run([sys.executable, "-B", str(index / "verify.py"), str(ROOT.parent / "Monograph")],
                   cwd=index, check=True)
    index = ROOT / "Chapter05/Intermediate"
    print("Checking Chapter 5 intermediate arguments", flush=True)
    subprocess.run([sys.executable, "-B", str(index / "verify.py"), str(ROOT.parent / "Monograph")],
                   cwd=index, check=True)
    quota = ROOT / "Chapter05/RollingQuota"
    print("Checking Section 5.8 source counts and adaptive preparation", flush=True)
    subprocess.run([sys.executable, "-B", str(quota / "jobs.py")], cwd=quota, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(quota / "test_inputs.py")], cwd=quota, check=True)
    trace = ROOT / "Chapter05/QuotaEvidence"
    subprocess.run([sys.executable, "-B", str(trace / "replay.py")], cwd=trace, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(trace / "test_replay.py")], cwd=trace, check=True)
    for folder in ("JointRank", "Rolling", "PrintedShort", "PrefixBase", "RawCut", "SourceCapacity", "CutMultiplicity", "PrefixLower", "PrefixFull"):
        chapter = ROOT / "Chapter05" / folder
        print(f"Checking Chapter 5 {folder}", flush=True)
        subprocess.run([sys.executable, "-B", str(chapter / "verify.py"), "--check-only"],
                       cwd=chapter, check=True)
    for name in ("Scales", "Joint", "Sieve", "Upper", "RowBounds", "Central", "Central06", "SixProbability", "Coverage32", "Coverage44", "LowPlane", "Plane56", "Inverse56", "Positive56", "Pivots56", "Box56", "Axis56", "Regular56", "Grid", "Classification", "Planar"):
        print(f"Checking {name}", flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT / "replay.py"), name], cwd=ROOT, check=True)
    print("Checking degree 56 histories in ordinary Euclidean coefficients", flush=True)
    quartic = ROOT / "Chapter06/Quartic56"
    subprocess.run([sys.executable, "-B", str(quartic / "replay.py")], cwd=quartic, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(quartic / "test_replay.py")], cwd=quartic, check=True)
    print("Checking the integer certificate source inventory", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "central_rows.py")], cwd=ROOT, check=True)
    print("Checking independent case receipts", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "row_receipts.py")], cwd=ROOT, check=True)
    if args.test:
        subprocess.run([sys.executable, "-B", str(ROOT / "test_row_receipts.py")], cwd=ROOT, check=True)
    print("Reconstructing both centers from the original seed rows", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "plane_witnesses.py"), "--all-columns"], cwd=ROOT, check=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "axis_witnesses.py")], cwd=ROOT, check=True)
    print("All selected evidence checks passed.")


if __name__ == "__main__":
    main()
