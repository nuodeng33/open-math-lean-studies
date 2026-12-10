"""Build and verify two paper deposits from allowlisted Git blobs."""

import argparse
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile, ZipInfo

RELEASE = Path(__file__).resolve().parent
REPO = RELEASE.parent.parent
COMMIT = "2a96b10547879cfae7c9df901e88c57015e78b8f"
UPSTREAM = "8f6a4a6fbbdb636935e6b60e216233e4cf0101c7"
REPOSITORY = "https://github.com/nuodeng33/open-math-lean-studies"
TREE = f"{REPOSITORY}/tree/{COMMIT}/NeuralNetworkResearch"
BLOBS = f"{REPOSITORY}/blob/{COMMIT}/NeuralNetworkResearch"
MAIS = f"https://github.com/Math-for-AI-Safety/MAIS/blob/{UPSTREAM}"
LICENSE_URL = "https://creativecommons.org/licenses/by/4.0/"
TIMESTAMP = (2026, 12, 10, 8, 34, 30)
VERIFIED_LEAN = {
    "MAISClipping": (
        "9a62086c5a78b646df33e5048bf63a3f006c04d69952fe49a56e687b49947e40",
        "4814f4f8055ea5ddb6661607db823352b32e61577f2e57f021e9cb45ed0f9d59",
    ),
    "MAISDecay": (
        "746352042d8b73972a1b9c127c61e53239ca8bf59ace4fc4ac1602832879dc0a",
        "8cb247c1a06282a761716924ad7f01a8061e843cc51135d78011b3125bbc829f",
    ),
}
LINK = re.compile(r"(?<=\]\()([^\s)]+)(?=\))")
DISCLOSURE = (
    "OpenAI Codex model agents assisted with derivation, proof and source checks, exact "
    "arithmetic, Lean formalization, drafting, and revision. The intended deposit "
    "creator's mathematical contribution and authorship remain to be confirmed. "
    "Human verification, external peer review, and priority remain unestablished."
)
COMMON = [
    "AUDIT-REFEREE.md", "Formal/lake-manifest.json", "Formal/lakefile.toml", "Formal/lean-toolchain",
]
PAPERS = {
    "clipped-projections": {
        "title": "Clipped projections in bottleneck ReLU reconstruction",
        "keywords": ["ReLU autoencoders", "superposition", "neuron-feature alignment",
                     "column sparsity", "dictionary recovery", "MAIS-O48", "MAIS-O49"],
        "abstract": (
            "For independent sparse-uniform features, any positive relaxation of perfect "
            "encoder-row alignment improves untied ReLU reconstruction. The frontier "
            "jumps at perfect alignment when the bottleneck width is at least two, and "
            "also with one hidden neuron at sparsity above 3/7. We construct distinct "
            "equal-loss local minima of full encoder and decoder rank. In the tied model "
            "with column sparsity one, both proposed calibration losses are strictly "
            "suboptimal for every allowed parameter triple. We solve the balanced "
            "opposite pair, prove its global optimality in stacks at sufficiently high "
            "sparsity when the feature count is twice the bottleneck width, and compare "
            "recovery-constrained frontiers in one dimension."
        ),
        "agenda": "A4", "questions": {"O48": 58, "O49": 60},
        "reserved_doi": "10.5281/zenodo.25040600",
        "guide": "READING-GUIDE-zh.md",
        "formal_note": "README.md", "module": "MAISClipping", "formal_log": "verification.txt",
        "proofs": ["MAIS-O48/PROOF.md", "MAIS-O48/FRONTIER-JUMP.md", "MAIS-O49/PROOF.md",
                   "MAIS-O49/RECOVERY-COMPARISON.md", "MAIS-O49/BALANCED-PAIR.md"],
        "files": ["verify_static.log"],
        "checks": ["verify_static.py", "MAIS-O49/verify_pair.py"],
        "requires_sympy": True,
    },
    "group-decay": {
        "title": "Sharp weight decay for ReLU networks on finite multiplication tables",
        "keywords": ["ReLU networks", "finite group multiplication", "weight decay",
                     "Clarke gradient flow", "spectral selection", "MAIS-O52", "MAIS-O57"],
        "abstract": (
            "We give an exact, width-independent weight-decay threshold for collapse to "
            "zero in one-hidden-layer ReLU networks trained by Clarke gradient flow on "
            "finite group multiplication tables. The threshold is at most "
            "1/(4 sqrt(2) |G|), with equality exactly for groups with an index-two "
            "subgroup. We classify the maximizers, bound the threshold on odd cyclic "
            "groups, and obtain a sharp critical norm decay of order t^(-1/2) on "
            "sign-character groups. When the index-two subgroup is unique, two open "
            "initialization sets have different normalized output spectra at finite "
            "times while both predictors converge to uniform."
        ),
        "agenda": "A5", "questions": {"O52": 59, "O57": 67},
        "reserved_doi": "10.5281/zenodo.25040669",
        "guide": "READING-GUIDE.zh-CN.md",
        "formal_note": "DECAY.md", "module": "MAISDecay", "formal_log": "verification-decay.txt",
        "proofs": ["MAIS-O52/PROOF.md", "MAIS-O52/EXACT-DECAY-THRESHOLD.md",
                   "MAIS-O52/EXTREMIZERS.md", "MAIS-O57/PROOF.md", "MAIS-O57/CRITICAL-SIGN-SELECTION.md"],
        "files": ["A5-AUDIT.md", "papers/group-decay/README.md", "papers/group-decay/SCOPE.md"],
        "checks": ["papers/group-decay/verify.py"],
        "requires_sympy": False,
    },
}


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sums(files):
    return "".join(f"{digest(data)}  {name}\n" for name, data in sorted(files.items())).encode()


def as_json(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def related_records(paper):
    agenda = paper["agenda"]
    links = [TREE, f"{MAIS}/agendas/{agenda}/MAIS-{agenda}.tex"]
    for problem, issue in paper["questions"].items():
        links.extend([f"{MAIS}/open-problems/MAIS-{problem}.md",
                      f"https://github.com/Math-for-AI-Safety/MAIS/issues/{issue}"])
    return links


def package_readme(slug, paper):
    base = f"papers/{slug}"
    proofs = "\n".join(f"- [{name}]({name})" for name in paper["proofs"])
    checks = "\n".join(f"python {name}" for name in paper["checks"])
    sympy = "Install sympy==1.14.0 for this paper's arithmetic replay.\n\n" if paper["requires_sympy"] else ""
    return f"""# {paper['title']}

[Manuscript PDF]({base}/{slug}.pdf) · [LaTeX source]({base}/{slug}.tex) · [中文阅读指南]({base}/{paper['guide']})

{paper['abstract']}

## Replay

Verify the extracted files against the [SHA-256 manifest](SHA256SUMS), for example
with sha256sum -c SHA256SUMS from the extraction root. Then run the finite
arithmetic checks from the same directory.

{sympy}~~~sh
{checks}
~~~

The scripts replay exact identities. For the formal theorem statements and
their verified scope, see the [Lean notes](Formal/{paper['formal_note']}) and
[compiler and axiom report](Formal/{paper['formal_log']}).
From Formal/, using the included toolchain and manifest, run:

~~~sh
lake exe cache get
lake build
~~~

Run tectonic -X compile {slug}.tex from {base}/ to typeset the
manuscript. PDF metadata can vary across builds. The SHA-256 manifest
identifies the staged PDF bytes.

## Mathematical source notes

{proofs}

[Separate AI referee reading](AUDIT-REFEREE.md) discusses the paper's
arguments in the context of the larger research program.

## Provenance

[Pinned Git tree]({TREE}) · [Path and source hashes](PROVENANCE.json) · [License draft](LICENSE.md)

The archive has a paper-specific Lake target. Cross-document links to
repository files outside this archive are mapped to the pinned Git tree.
The provenance manifest lists these adaptations and the generated files.

{DISCLOSURE}
""".encode()


def relative_target(source, url):
    path, _, anchor = url.partition("#")
    if not path or "://" in path or path.startswith("mailto:"):
        return None
    name = posixpath.normpath(posixpath.join(posixpath.dirname(source), path))
    return name, f"#{anchor}" if anchor else ""


def link_markdown(source, data, archived, tracked):
    def replace(match):
        url = match[1]
        target = relative_target(source, url)
        if target is None or target[0] in archived:
            return url
        name, fragment = target
        if name in tracked:
            return f"{BLOBS}/{name}{fragment}"
        raise ValueError(f"Unknown link in {source}: {url}")

    return LINK.sub(replace, data.decode()).encode()


def archive_payload(slug, paper, tracked):
    base = f"papers/{slug}"
    module = paper["module"]
    paths = set(COMMON + paper["proofs"] + paper["files"] + paper["checks"] + [
        f"{base}/{slug}.pdf", f"{base}/{slug}.tex", f"{base}/{paper['guide']}",
        f"Formal/{module}.lean", f"Formal/{paper['formal_note']}", f"Formal/{paper['formal_log']}",
    ])
    sources = {name: git("cat-file", "blob", f"{COMMIT}:NeuralNetworkResearch/{name}")
               for name in sorted(paths)}
    archived = dict(sources)
    changes = {}
    for name in sorted(paths):
        if name.endswith(".md"):
            edited = link_markdown(name, sources[name], archived, tracked)
            if edited != sources[name]:
                archived[name] = edited
                changes[name] = "Relative links outside the archive point to committed GitHub files."

    name = "Formal/lakefile.toml"
    omitted = next(other["module"] for other in PAPERS.values() if other is not paper)
    toml = archived[name].decode()
    toml = re.sub(r"^defaultTargets = .+$", f'defaultTargets = ["{module}"]', toml, flags=re.M)
    toml = re.sub(rf'\[\[lean_lib\]\]\r?\nname = "{omitted}"\r?\n\r?\n', "", toml)
    if omitted in toml or module not in toml:
        raise ValueError("Formal archive target mismatch")
    archived[name] = toml.encode()
    changes[name] = "Retained this paper's library target and kept all dependency pins."

    formal_name = f"Formal/{module}.lean"
    report = archived[f"Formal/{paper['formal_log']}"].decode()
    reported = re.search(r"SHA-256 ([a-f0-9]{64})", report, re.I)[1].lower()
    formal = archived[formal_name]
    if digest(formal) != reported:
        if (reported, digest(formal)) != VERIFIED_LEAN[module]:
            raise ValueError("Unrecorded difference between the Lean source and compiler report")
        changes[formal_name] = (
            "Committed blob unchanged. The historical report hashes a mixed-line-ending "
            "working copy compared equal to this blob after LF normalization."
        )

    archived["README.md"] = package_readme(slug, paper)
    archived["LICENSE.md"] = (
        "# Draft license information\n\n"
        f"The proposed deposit license is [Creative Commons Attribution 4.0 International]({LICENSE_URL}) "
        "for materials in this release that the depositor is entitled to license. "
        "Existing third-party license terms continue to apply to named references and dependencies.\n"
    ).encode()
    archived["PROVENANCE.json"] = as_json({
        "git_commit": COMMIT, "git_tree": TREE, "upstream_mais_commit": UPSTREAM,
        "files": {name: {"git_blob_sha256": digest(sources[name]), "archive_sha256": digest(archived[name]),
                         **({"note": changes[name]} if name in changes else {})}
                  for name in sorted(sources)},
        "generated_files": ["README.md", "LICENSE.md", "PROVENANCE.json", "SHA256SUMS"],
    })
    archived["SHA256SUMS"] = sums(archived)
    return archived


def zip_bytes(files):
    content = BytesIO()
    with ZipFile(content, "w") as archive:
        for name, data in sorted(files.items()):
            info = ZipInfo(name, date_time=TIMESTAMP)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_STORED)
    return content.getvalue()


def validate_extraction(root, expected):
    found = {file.relative_to(root).as_posix() for file in root.rglob("*") if file.is_file()}
    if found != set(expected):
        raise ValueError("Extracted files do not match the allowlist")
    for name, data in expected.items():
        if (root / name).read_bytes() != data:
            raise ValueError(f"Extracted bytes differ for {name}")
        if name.endswith(".md"):
            for match in LINK.finditer(data.decode()):
                target = relative_target(name, match[1])
                if target and target[0] not in found:
                    raise ValueError(f"Broken link in {name}: {match[1]}")
    manifest = sums({name: data for name, data in expected.items() if name != "SHA256SUMS"})
    if (root / "SHA256SUMS").read_bytes() != manifest:
        raise ValueError("Invalid archive manifest")


def replay(zip_path, files, paper, lean, lean_path):
    with TemporaryDirectory(prefix="extract-", dir=RELEASE) as temp:
        root = Path(temp)
        with ZipFile(zip_path) as archive:
            for name in archive.namelist():
                path = PurePosixPath(name)
                if path.is_absolute() or ".." in path.parts or "\\" in name or ":" in name:
                    raise ValueError(f"Unsafe ZIP path {name}")
            if archive.testzip() is not None:
                raise ValueError("Invalid ZIP CRC")
            archive.extractall(root)
        validate_extraction(root, files)
        log = ["ZIP CRC, manifest, paths, links, and exact allowlist verified."]
        for script in paper["checks"]:
            output = subprocess.check_output([sys.executable, str(root / script)], cwd=root, text=True)
            log.extend([f"$ python {script}", output.rstrip()])
        if lean:
            module = paper["module"]
            command = [lean, "-o", f"{module}.olean", f"{module}.lean"]
            output = subprocess.check_output(
                command, cwd=root / "Formal", env=dict(os.environ, LEAN_PATH=lean_path), text=True,
            )
            if "depends on axioms:" not in output:
                raise ValueError("The Lean build did not emit the expected axiom report")
            log.extend([f"$ lean -o {module}.olean {module}.lean", output.rstrip()])
        else:
            log.append("Previous Lean check recorded in the packaged compiler log.")
        return ("\n".join(log) + "\n").encode()


def build(slug, tracked, lean, lean_path):
    paper = PAPERS[slug]
    files = archive_payload(slug, paper, tracked)
    base = f"papers/{slug}"
    out = RELEASE / slug
    out.mkdir(exist_ok=True)
    zip_name = f"{slug}-reproduction.zip"
    attachments = {f"{slug}.{ext}": files[f"{base}/{slug}.{ext}"] for ext in ("pdf", "tex")}
    attachments[zip_name] = zip_bytes(files)
    if attachments[zip_name] != zip_bytes(archive_payload(slug, paper, tracked)):
        raise ValueError("Nonreproducible ZIP")
    for name, data in attachments.items():
        destination = out / name
        if not destination.is_file() or destination.read_bytes() != data:
            destination.write_bytes(data)
    metadata = {
        "status": "local deposit draft for author verification",
        "reserved_doi": {"identifier": paper["reserved_doi"], "status": "reserved for draft only"},
        "resource_type": "publication-preprint",
        "title": paper["title"], "language": "eng", "version": "1.0-rc1",
        "intended_creators": [{"name": "Minrui Xu", "orcid": "https://orcid.org/0009-0004-9123-7093"}],
        "keywords": paper["keywords"], "abstract": paper["abstract"],
        "license": {"id": "CC-BY-4.0", "url": LICENSE_URL, "status": "proposed deposit license"},
        "related_records": related_records(paper),
        "research_commit": COMMIT,
        "ai_and_human_contribution_disclosure": DISCLOSURE,
        "attachments": {name: {"sha256": digest(data), "bytes": len(data)}
                        for name, data in attachments.items()},
    }
    (out / "deposit-draft.json").write_bytes(as_json(metadata))
    (out / "SHA256SUMS").write_bytes(sums(attachments))
    (out / "replay.log").write_bytes(replay(out / zip_name, files, paper, lean, lean_path))
    for name, data in attachments.items():
        if (out / name).read_bytes() != data:
            raise ValueError(f"Staging mismatch for {name}")
    print(f"{slug}: {len(files)} ZIP entries; SHA-256 {digest(attachments[zip_name])}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Optional executable for replay against pinned local mathlib")
    parser.add_argument("--lean-path", help="LEAN_PATH containing pinned mathlib and dependencies")
    args = parser.parse_args()
    if bool(args.lean) != bool(args.lean_path):
        parser.error("--lean and --lean-path must be supplied together")
    prefix = "NeuralNetworkResearch/"
    tracked = {name[len(prefix):] for name in git("ls-tree", "-r", "--name-only", COMMIT, "--", prefix)
               .decode().splitlines() if name.startswith(prefix)}
    for slug in PAPERS:
        build(slug, tracked, args.lean, args.lean_path)
