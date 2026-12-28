"""Check the saved evidence for all integrated packets from any directory."""
from pathlib import Path
import argparse
from concurrent.futures import ThreadPoolExecutor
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


def schedule(args, run, announce):
    for path in PACKETS:
        for script in (["replay.py", "test_replay.py"] if args.test else ["replay.py"]):
            announce(f"Running {(path / script).relative_to(ROOT)}", flush=True)
            run([sys.executable, "-B", str(path / script)], cwd=path, check=True)
    direct = ROOT / "Direct019"
    announce("Checking the direct candidate sources for 019", flush=True)
    run([sys.executable, "-B", str(direct / "replay.py")], cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(direct / "test_replay.py")], cwd=ROOT, check=True)
    compact = ROOT / "Compact019"
    announce("Checking the compact source plan for 019", flush=True)
    run([sys.executable, "-B", str(compact / "replay.py")], cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(compact / "test_replay.py")], cwd=ROOT, check=True)
    chart019 = ROOT / "Branches019"
    announce("Checking the three restricted systems of 019 and verified cases", flush=True)
    for case in ("axis", "singular", "zerof"):
        run([sys.executable, "-B", str(chart019 / "replay.py"), "--case", case],
                       cwd=ROOT, check=True)
    run([sys.executable, "-B", str(ROOT / "Branches019Receipts/replay.py")],
                   cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(chart019 / "test_replay.py")],
                       cwd=ROOT, check=True)
    links = ROOT / "LinkedEnds"
    announce("Checking original-equation input maps for systems 177 and 193", flush=True)
    for case in ("177", "193"):
        run([sys.executable, "-B", str(links / "jobs.py"), "--case", case],
                       cwd=links, check=True)
    if args.test:
        run([sys.executable, "-B", str(links / "test_jobs.py")], cwd=links, check=True)
    finitejobs = ROOT / "FiniteJobs"
    announce("Checking Chapter 3 candidate inputs", flush=True)
    run([sys.executable, "-B", str(finitejobs / "jobs.py")], cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(finitejobs / "test_jobs.py")], cwd=ROOT, check=True)
    announce("Checking Chapter 3 independent finite-field receipts", flush=True)
    run([sys.executable, "-B", str(ROOT / "FiniteReceipts/replay.py")],
                   cwd=ROOT, check=True)
    run([sys.executable, "-B", str(ROOT / "WideReceipts/replay.py")],
                   cwd=ROOT, check=True)
    run([sys.executable, "-B", str(ROOT / "LargeReceipts/replay.py")],
                   cwd=ROOT, check=True)
    run([sys.executable, "-B", str(ROOT / "SplitReceipts/replay.py")],
                   cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(ROOT / "SplitReceipts/test_replay.py")],
                       cwd=ROOT, check=True)
    run([sys.executable, "-B", str(ROOT / "LinkedReceipts/replay.py"),
                    *(["--test"] if args.test else [])], cwd=ROOT, check=True)
    for k in ("1", "6"):
        announce(f"Checking Chapter 5 printed Jacobian input {k}", flush=True)
        run([sys.executable, "-B", str(ROOT / "Chapter05/PrintedJ/jobs.py"),
                        "--case", k], cwd=ROOT, check=True)
    announce("Checking archived Jacobian builds", flush=True)
    printed = ROOT / "Chapter05/PrintedJ"
    run([sys.executable, "-B", str(printed / "verify_closure.py")], cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(printed / "test_baseline.py")], cwd=ROOT, check=True)
    announce("Checking Chapter 5 returned kernel transcripts", flush=True)
    remote = ROOT / "Chapter05/RemoteEvidence"
    run([sys.executable, "-B", str(remote / "replay.py")], cwd=remote, check=True)
    run([sys.executable, "-B", str(ROOT / "Chapter05/Transfer/check_endpoints.py")],
                   cwd=ROOT, check=True)
    printed_table = ROOT / "Chapter05/PrintedTable"
    announce("Checking the full printed table inputs", flush=True)
    verify_printed_sources(printed_table)
    run([sys.executable, "-B", str(printed_table / "jobs.py"), "--case", "table"],
                   cwd=printed_table, check=True)
    if args.test:
        run([sys.executable, "-B", str(printed_table / "test_inputs.py")],
                       cwd=printed_table, check=True)
    index = ROOT / "Chapter05/Published"
    announce("Checking Chapter 5 first edition index", flush=True)
    run([sys.executable, "-B", str(index / "verify.py"), str(ROOT.parent / "Monograph")],
                   cwd=index, check=True)
    index = ROOT / "Chapter05/Intermediate"
    announce("Checking Chapter 5 intermediate arguments", flush=True)
    run([sys.executable, "-B", str(index / "verify.py"), str(ROOT.parent / "Monograph")],
                   cwd=index, check=True)
    quota = ROOT / "Chapter05/RollingQuota"
    announce("Checking Section 5.8 source counts and adaptive preparation", flush=True)
    run([sys.executable, "-B", str(quota / "jobs.py")], cwd=quota, check=True)
    if args.test:
        run([sys.executable, "-B", str(quota / "test_inputs.py")], cwd=quota, check=True)
    trace = ROOT / "Chapter05/QuotaEvidence"
    run([sys.executable, "-B", str(trace / "replay.py")], cwd=trace, check=True)
    if args.test:
        run([sys.executable, "-B", str(trace / "test_replay.py")], cwd=trace, check=True)
    for folder in ("JointRank", "Rolling", "PrintedShort", "PrefixBase", "RawCut", "SourceCapacity", "CutMultiplicity", "PrefixLower", "PrefixFull"):
        chapter = ROOT / "Chapter05" / folder
        announce(f"Checking Chapter 5 {folder}", flush=True)
        run([sys.executable, "-B", str(chapter / "verify.py"), "--check-only"],
                       cwd=chapter, check=True)
    for name in ("Scales", "Joint", "Sieve", "Upper", "RowBounds", "Central", "Central06", "SixProbability", "Coverage32", "Coverage44", "LowPlane", "Plane56", "Inverse56", "Positive56", "Pivots56", "Box56", "Axis56", "Regular56", "Grid", "Classification", "Planar"):
        announce(f"Checking {name}", flush=True)
        run([sys.executable, "-B", str(ROOT / "replay.py"), name], cwd=ROOT, check=True)
    announce("Checking degree 56 histories in ordinary Euclidean coefficients", flush=True)
    quartic = ROOT / "Chapter06/Quartic56"
    run([sys.executable, "-B", str(quartic / "replay.py")], cwd=quartic, check=True)
    if args.test:
        run([sys.executable, "-B", str(quartic / "test_replay.py")], cwd=quartic, check=True)
    announce("Checking the integer certificate source inventory", flush=True)
    run([sys.executable, "-B", str(ROOT / "central_rows.py")], cwd=ROOT, check=True)
    announce("Checking independent case receipts", flush=True)
    run([sys.executable, "-B", str(ROOT / "row_receipts.py")], cwd=ROOT, check=True)
    if args.test:
        run([sys.executable, "-B", str(ROOT / "test_row_receipts.py")], cwd=ROOT, check=True)
    announce("Reconstructing both centers from the original seed rows", flush=True)
    run([sys.executable, "-B", str(ROOT / "plane_witnesses.py"), "--all-columns"], cwd=ROOT, check=True)
    run([sys.executable, "-B", str(ROOT / "axis_witnesses.py")], cwd=ROOT, check=True)


def batch(args):
    """Build the same ordered work list for the serial and parallel readers."""
    commands = []
    messages = []

    def announce(text, **kwargs):
        messages.append(text)

    def record(argv, *, cwd, check):
        if not check:
            raise ValueError("unchecked command")
        commands.append((list(messages), argv, cwd))
        messages.clear()

    schedule(args, record, announce)
    if messages or not commands:
        raise ValueError("incomplete command list")
    return commands


def check_one(item):
    messages, argv, cwd = item
    result = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return messages, result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true", help="also exercise rejection of invalid evidence")
    p.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                   help="number of independent evidence readers to run concurrently")
    args = p.parse_args()
    commands = batch(args)
    print(f"Checking {len(commands)} commands with {args.jobs} worker(s)", flush=True)
    checked = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for messages, result in pool.map(check_one, commands):
            for message in messages:
                print(message, flush=True)
            sys.stdout.buffer.write(result.stdout)
            sys.stdout.buffer.flush()
            result.check_returncode()
            checked += 1
    if checked != len(commands):
        raise ValueError("incomplete replay")
    print(f"Verified {checked} commands", flush=True)
    print("All selected evidence checks passed.")


if __name__ == "__main__":
    main()
