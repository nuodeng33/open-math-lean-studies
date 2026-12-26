"""Input and rejection tests for the finite-field job runner."""
from pathlib import Path
import argparse
import re

import jobs


def reject(fn, *args):
    try:
        fn(*args)
    except (ValueError, UnicodeError, KeyError, IndexError):
        return
    raise RuntimeError("altered input accepted")


def main(repo):
    for tag in jobs.CASES:
        plan, case, files = jobs.inputs(repo, tag)
        src = files[case["original_module"]].decode()
        end = files[case["endpoint_module"]].decode()
        ar = jobs.json.loads(jobs.lzma.decompress((repo/jobs.BASES).read_bytes()))
        swapped = re.sub("0x[0-9a-f]+", lambda m:hex(int(m.group(), 16) ^ 1), src, count=1)
        reject(jobs.compare_equations, case, ar, swapped, end)
        reject(jobs.compare_equations, case, ar, src, end.replace("Ideal.span", "Ideal.bad"))
        reject(jobs.compare_equations, dict(case, row_sha256="0"*64), ar, src, end)
        reject(jobs.compare_equations, dict(case, variables=case["variables"][::-1]), ar, src, end)
        reject(jobs.check_kernel, "", files)
        reject(jobs.check_kernel, "replaying Unknown\n", files)
    reject(jobs.read_audit, "AUDIT A 2 1 P\n", {"A"}, "g")
    reject(jobs.read_audit, "AUDIT A 1 0 P\n", {"A"}, "g")
    reject(jobs.read_audit, "AUDIT A 1 0 Z\n", {"A"}, "g")
    reject(jobs.axioms, "'g' depends on axioms: [sorryAx]", "g")
    reject(jobs.axioms, "'g' depends on axioms: [propext, propext]", "g")
    reject(jobs.axioms, "'wrong' depends on axioms: [propext]", "g")
    reject(jobs.inputs, repo, "019")
    payload = {"text": "".join(jobs.digest(bytes([i % 256, i // 256])) for i in range(650))}
    encoded = jobs.encode(payload)
    pieces = [encoded[i:i+jobs.SLICE] for i in range(0, len(encoded), jobs.SLICE)]
    if len(pieces) < 2 or jobs.unpack(b"".join(pieces)) != payload:
        raise RuntimeError("transport")
    print("Source checks, 37 rejections and multi-piece transport passed. No certificate acceptance.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=jobs.HERE.parent.parent)
    main(ap.parse_args().repo.resolve())
