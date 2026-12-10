"""Build the corrected public v1 manuscripts alongside their frozen reproduction archives."""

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
UPSTREAM = "8f6a4a6fbbdb636935e6b60e216233e4cf0101c7"
REPOSITORY = "https://github.com/nuodeng33/open-math-lean-studies"
MAIS = f"https://github.com/Math-for-AI-Safety/MAIS/blob/{UPSTREAM}"
LICENSE_URL = "https://creativecommons.org/licenses/by/4.0/"
TIMESTAMP = (2026, 12, 10, 8, 34, 30)
MANUSCRIPT_CORRECTION_COMMIT = "b9f7edb1eeab9541269d82ce183c3506db9019f9"
VERIFIED_LEAN = {
    "MAISAlignment": (
        "654a358b70977aba276aacda493bc249686a46a8e659246d0d5f36d503522bf7",
        "c41e548c2af9bb55dd294af5ed3d665da2dc34eb6c88074972c0aa4119f0d1fc",
    ),
    "MAISClipping": (
        "9a62086c5a78b646df33e5048bf63a3f006c04d69952fe49a56e687b49947e40",
        "4814f4f8055ea5ddb6661607db823352b32e61577f2e57f021e9cb45ed0f9d59",
    ),
    "MAISCosetSelection": (
        "e6d35ee66622fb9ab0e5ec2d38ed782c13e561c47a085a6887515bb18b20e1d9",
        "c24e6bbff8b40f90cd8ff68c2d7420df39caa1b316fea537d832d9ef757e75c4",
    ),
    "MAISDecay": (
        "746352042d8b73972a1b9c127c61e53239ca8bf59ace4fc4ac1602832879dc0a",
        "8cb247c1a06282a761716924ad7f01a8061e843cc51135d78011b3125bbc829f",
    ),
    "MAISDecayObjective": (
        "8abb39f3543a21d066c94fac93d35a42a400c70e9de14f1cd04278716bdf7820",
        "df738f7c5862e27ad9c65ab619f69dbfcc569924a746623fd1bdb4c5ddf76eef",
    ),
    "MAISTiltedPair": (
        "ea4f150d723e4ef4ff010d5e9350b28b388834a5de2a8243a89da4039c94283d",
        "9e8e2fdbee15034ad4292e1df4c0dccab217e8504cb131f749a32a57a7509db2",
    ),
}
LINK = re.compile(r"(?<=\]\()([^\s)]+)(?=\))")
AUTHOR = "Minrui Xu"
ORCID = "https://orcid.org/0009-0004-9123-7093"
AI_ASSISTANCE = (
    "OpenAI Codex agents developed and checked the mathematical arguments, drafted "
    "the manuscript, and wrote and ran the verification code. "
    "The named author is responsible for the manuscript."
)
COMMON = [
    "AUDIT-REFEREE.md", "Formal/lake-manifest.json", "Formal/lakefile.toml", "Formal/lean-toolchain",
]
PAPERS = {
    "clipped-projections": {
        "commit": "39e63183002f2785f005470cc74b92be34d5e07b",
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
        "formal": [
            ("MAISClipping", "README.md", "verification.txt"),
            ("MAISTiltedPair", "TILTED-PAIR.md", "verification-tilted-pair.txt"),
            ("MAISAlignment", "ALIGNMENT.md", "verification-alignment.txt"),
            ("MAISAlignmentFrontier", "ALIGNMENT-FRONTIER.md", "verification-alignment-frontier.txt"),
        ],
        "proofs": ["MAIS-O48/PROOF.md", "MAIS-O48/FRONTIER-JUMP.md", "MAIS-O49/PROOF.md",
                   "MAIS-O49/RECOVERY-COMPARISON.md", "MAIS-O49/BALANCED-PAIR.md"],
        "files": ["verify_static.log"],
        "checks": ["verify_static.py", "MAIS-O49/verify_pair.py"],
        "requires_sympy": True,
    },
    "group-decay": {
        "commit": "39e63183002f2785f005470cc74b92be34d5e07b",
        "title": "Weight decay and selection of accurate ReLU circuits on finite multiplication tables",
        "keywords": ["ReLU networks", "finite group multiplication", "weight decay",
                     "Clarke gradient flow", "spectral selection", "coset circuits",
                     "mechanistic interpretability", "MAIS-O52", "MAIS-O57"],
        "abstract": (
            "We give an exact, width-independent weight-decay threshold for collapse to "
            "zero in one-hidden-layer ReLU networks trained by Clarke gradient flow on "
            "finite group multiplication tables with mean cross-entropy and Euclidean "
            "squared weight decay. The threshold is at most "
            "1/(4 sqrt(2) |G|), with equality exactly for groups with an index-two "
            "subgroup. We classify the maximizers, bound the threshold on odd cyclic "
            "groups, and prove a critical norm rate of order t^(-1/2), with matching "
            "trajectories on sign-character groups. At and above critical decay, "
            "groups with a unique index-two subgroup admit sign-only and empty "
            "normalized spectra on open sets even as both predictors become uniform. "
            "On S5 at the common subcritical "
            "decay 5265/(84938 sqrt(2) 120), two explicit width-128 local minima use all their "
            "hidden units and predict every product with a positive logit margin. "
            "Each predictor attracts a full-dimensional open set under every complete "
            "Clarke trajectory, giving positive mass under every positive Gaussian "
            "initialization scale. The key sets threshold the normalized centered "
            "output-logit correlations with irreducible-character tensors. The two "
            "sets are standard-only and standard-plus-sign for thresholds in (0, 1/20]. "
            "Two other circuits at a second common decay "
            "realize the empirical candidate key sets and improve on uniform "
            "cross-entropy, with ties for the highest score."
        ),
        "agenda": "A5", "questions": {"O52": 59, "O57": 67},
        "reserved_doi": "10.5281/zenodo.25040669",
        "guide": "READING-GUIDE.zh-CN.md",
        "formal": [
            ("MAISDecay", "DECAY.md", "verification-decay.txt"),
            ("MAISDecayObjective", "DECAY-OBJECTIVE.md", "verification-objective.txt"),
            ("MAISCosetSelection", "COSET-SELECTION.md", "verification-coset-selection.txt"),
        ],
        "proofs": ["MAIS-O52/PROOF.md", "MAIS-O52/EXACT-DECAY-THRESHOLD.md",
                   "MAIS-O52/EXTREMIZERS.md", "MAIS-O57/PROOF.md", "MAIS-O57/CRITICAL-SIGN-SELECTION.md",
                   "MAIS-O57/TASK-IMPROVING-SELECTION.md", "MAIS-O57/TASK-SELECTION-REVIEW.md",
                   "MAIS-O57/LIVE-REPLICATION.md"],
        "files": ["A5-AUDIT.md", "papers/group-decay/README.md", "papers/group-decay/SCOPE.md"],
        "checks": ["papers/group-decay/verify.py", "papers/group-decay/verify_task_improving_selection.py",
                   "MAIS-O57/verify_task_improving_selection.py"],
        "verification_scope": (
            "The two paper verifiers replay exact finite-group counts, subgroup "
            "multiplicities, and rational inequalities. The note-side standalone "
            "checker additionally covers the earlier dormant-slot comparison. "
            "The Lean modules verify the correlation bounds and exact objective "
            "threshold, and the ReLU formulas, common-decay classification margins, "
            "width-128 positive gates, and count and balance identities for the two "
            "perfect classifiers. "
            "The full-space local minima, trajectory trapping, positive-mass basins, "
            "and key-set conclusions are proved by the manuscript's classical arguments."
        ),
        "requires_sympy": False,
    },
}


def git(*args):
    return subprocess.check_output(["git", "-C", str(REPO), *args])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def md5(data):
    return hashlib.md5(data, usedforsecurity=False).hexdigest()


def sums(files, checksum=digest):
    return "".join(f"{checksum(data)}  {name}\n" for name, data in sorted(files.items())).encode()


def as_json(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()


def source_url(paper, kind):
    return f"{REPOSITORY}/{kind}/{paper['commit']}/NeuralNetworkResearch"


def related_records(paper):
    agenda = paper["agenda"]
    links = [source_url(paper, "tree"), f"{MAIS}/agendas/{agenda}/MAIS-{agenda}.tex"]
    for problem, issue in paper["questions"].items():
        links.extend([f"{MAIS}/open-problems/MAIS-{problem}.md",
                      f"https://github.com/Math-for-AI-Safety/MAIS/issues/{issue}"])
    return links


def package_readme(slug, paper):
    base = f"papers/{slug}"
    proofs = "\n".join(f"- [{name}]({name})" for name in paper["proofs"])
    checks = "\n".join(f"python {name}" for name in paper["checks"])
    sympy = "Install sympy==1.14.0 for this paper's arithmetic replay.\n\n" if paper["requires_sympy"] else ""
    formal_links = "\n".join(
        f"- [{module}](Formal/{module}.lean) · [Scope](Formal/{note}) · [Axiom report](Formal/{report})"
        for module, note, report in paper["formal"]
    )
    scope = paper.get("verification_scope")
    scope = f"{scope}\n\n" if scope else ""
    return f"""# {paper['title']}

{AUTHOR} · [ORCID 0009-0004-9123-7093]({ORCID}) · Research draft, 10 December 2026

[Manuscript PDF]({base}/{slug}.pdf) · [LaTeX source]({base}/{slug}.tex) · [中文阅读指南]({base}/{paper['guide']})

{paper['abstract']}

## Replay

Verify the extracted files against the [SHA-256 manifest](SHA256SUMS), for example
with sha256sum -c SHA256SUMS from the extraction root. Then run the finite
arithmetic checks from the same directory.

{sympy}~~~sh
{checks}
~~~

The scripts replay exact identities. The Lean modules appear below in
dependency order, with notes on the statements and compiler results.

{formal_links}

{scope}From Formal/, using the included toolchain and manifest, run:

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

[Pinned Git tree]({source_url(paper, "tree")}) · [Path and source hashes](PROVENANCE.json) · [License draft](LICENSE.md)

The archive has a paper-specific Lake target. Cross-document links to
repository files outside this archive are mapped to the pinned Git tree.
The provenance manifest lists these adaptations and the generated files.

## AI assistance

{AI_ASSISTANCE}
""".encode()


def relative_target(source, url):
    path, _, anchor = url.partition("#")
    if not path or "://" in path or path.startswith("mailto:"):
        return None
    name = posixpath.normpath(posixpath.join(posixpath.dirname(source), path))
    return name, f"#{anchor}" if anchor else ""


def link_markdown(source, data, archived, tracked, paper):
    def replace(match):
        url = match[1]
        target = relative_target(source, url)
        if target is None or target[0] in archived:
            return url
        name, fragment = target
        if name in tracked:
            return f"{source_url(paper, 'blob')}/{name}{fragment}"
        raise ValueError(f"Unknown link in {source}: {url}")

    return LINK.sub(replace, data.decode()).encode()


def archive_payload(slug, paper, tracked):
    base = f"papers/{slug}"
    modules = [module for module, _, _ in paper["formal"]]
    paths = set(COMMON + paper["proofs"] + paper["files"] + paper["checks"] + [
        f"{base}/{slug}.pdf", f"{base}/{slug}.tex", f"{base}/{paper['guide']}",
    ])
    for module, note, report in paper["formal"]:
        paths.update((f"Formal/{module}.lean", f"Formal/{note}", f"Formal/{report}"))
    sources = {name: git("cat-file", "blob", f"{paper['commit']}:NeuralNetworkResearch/{name}")
               for name in sorted(paths)}
    archived = dict(sources)
    changes = {}
    for name in sorted(paths):
        if name.endswith(".md"):
            edited = link_markdown(name, sources[name], archived, tracked, paper)
            if edited != sources[name]:
                archived[name] = edited
                changes[name] = "Relative links outside the archive point to committed GitHub files."

    name = "Formal/lakefile.toml"
    toml = archived[name].decode()
    library_pattern = r'\[\[lean_lib\]\]\r?\nname = "([^"]+)"\r?\n\r?\n'
    if not set(modules).issubset(re.findall(library_pattern, toml)):
        raise ValueError("Formal archive target mismatch")
    libraries = "\n".join(f'[[lean_lib]]\nname = "{module}"\n' for module in modules)
    toml = re.sub(r"^defaultTargets = .+$", f"defaultTargets = {json.dumps(modules)}", toml, flags=re.M)
    toml = re.sub(library_pattern, "", toml).replace("[[require]]", f"{libraries}\n[[require]]")
    archived[name] = toml.encode()
    changes[name] = "Retained this paper's library targets in replay order and kept all dependency pins."

    for module, _, log_name in paper["formal"]:
        formal_name = f"Formal/{module}.lean"
        report = archived[f"Formal/{log_name}"].decode()
        reported = re.search(rf"{module}\.lean SHA-256[: ]+([a-f0-9]{{64}})", report, re.I)[1].lower()
        formal = archived[formal_name]
        if "depends on axioms:" not in report:
            raise ValueError(f"Missing axiom report for {module}")
        if digest(formal) != reported:
            if (reported, digest(formal)) != VERIFIED_LEAN.get(module):
                raise ValueError(f"Unrecorded difference between {module} and compiler report")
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
        "git_commit": paper["commit"], "git_tree": source_url(paper, "tree"), "upstream_mais_commit": UPSTREAM,
        "lean_dependency_order": modules,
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


def replay(zip_data, files, slug, paper, lean, lean_path, tectonic):
    with TemporaryDirectory(prefix="mais-release-") as temp:
        root = Path(temp)
        with ZipFile(BytesIO(zip_data)) as archive:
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
            formal_dir = root / "Formal"
            env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(formal_dir), lean_path)))
            log.append(subprocess.check_output([lean, "--version"], text=True).strip())
            for module, _, report in paper["formal"]:
                command = [lean, "-o", f"{module}.olean", f"{module}.lean"]
                output = subprocess.check_output(command, cwd=formal_dir, env=env, text=True)
                expected = {
                    line.strip() for line in (formal_dir / report).read_text(encoding="utf-8").splitlines()
                    if "depends on axioms:" in line or "does not depend on any axioms" in line
                }
                actual = {
                    line.strip() for line in output.splitlines()
                    if "depends on axioms:" in line or "does not depend on any axioms" in line
                }
                if not expected or actual != expected or "sorryAx" in output:
                    raise ValueError(f"Unexpected Lean axiom report for {module}")
                log.extend([f"$ lean -o {module}.olean {module}.lean", output.rstrip()])
        else:
            log.append("Previous Lean checks are recorded in the packaged compiler logs.")
        if tectonic:
            paper_dir = root / "papers" / slug
            pdf_name = f"{slug}.pdf"
            old_pdf = (paper_dir / pdf_name).read_bytes()
            rebuilt = paper_dir / "rebuilt"
            rebuilt.mkdir()
            subprocess.run(
                [tectonic, "-X", "compile", f"{slug}.tex", "--outdir", str(rebuilt), "--keep-logs"],
                cwd=paper_dir, check=True,
            )
            latex_log = (rebuilt / f"{slug}.log").read_text(encoding="utf-8")
            if "Overfull" in latex_log or "undefined references" in latex_log:
                raise ValueError(f"TeX layout or reference error in {slug}")
            if not (rebuilt / pdf_name).read_bytes().startswith(b"%PDF-"):
                raise ValueError(f"Tectonic did not produce a PDF for {slug}")
            if old_pdf != (paper_dir / pdf_name).read_bytes():
                raise ValueError(f"Archived PDF unexpectedly mutated for {slug}")
            log.append(f"$ tectonic -X compile {slug}.tex (built an independent PDF from the extracted source)")
        return ("\n".join(log) + "\n").encode()


def build(slug, tracked, lean, lean_path, tectonic):
    paper = PAPERS[slug]
    files = archive_payload(slug, paper, tracked)
    base = f"papers/{slug}"
    out = RELEASE / slug
    out.mkdir(exist_ok=True)
    zip_name = f"{slug}-reproduction.zip"
    attachments = {
        name: git("cat-file", "blob", f"{MANUSCRIPT_CORRECTION_COMMIT}:NeuralNetworkResearch/{base}/{name}")
        for name in (f"{slug}.pdf", f"{slug}.tex")
    }
    attachments[zip_name] = zip_bytes(files)
    if attachments[zip_name] != zip_bytes(archive_payload(slug, paper, tracked)):
        raise ValueError("Nonreproducible ZIP")
    archive_path = out / zip_name
    if archive_path.exists() and archive_path.read_bytes() != attachments[zip_name]:
        raise ValueError(f"Existing frozen archive differs from the original v1 payload: {archive_path}")
    replay_log = replay(attachments[zip_name], files, slug, paper, lean, lean_path, tectonic)
    for name, data in attachments.items():
        destination = out / name
        if not destination.is_file() or destination.read_bytes() != data:
            destination.write_bytes(data)
    metadata = {
        "status": "local research draft",
        "reserved_doi": {"identifier": paper["reserved_doi"], "status": "reserved for draft only"},
        "resource_type": "publication-preprint",
        "title": paper["title"], "language": "eng", "version": "1.0-rc1",
        "intended_creators": [{"name": AUTHOR, "orcid": ORCID}],
        "keywords": paper["keywords"], "abstract": paper["abstract"],
        "license": {"id": "CC-BY-4.0", "url": LICENSE_URL, "status": "proposed deposit license"},
        "related_records": related_records(paper),
        "research_commit": paper["commit"],
        "standalone_manuscript": {
            "source_commit": MANUSCRIPT_CORRECTION_COMMIT,
            "note": "Standalone PDF and TeX carry the wording correction. The reproduction ZIP retains the original public v1 snapshot.",
        },
        "ai_and_human_contribution_disclosure": AI_ASSISTANCE,
        "attachments": {name: {"sha256": digest(data), "md5": md5(data), "bytes": len(data)}
                        for name, data in attachments.items()},
    }
    (out / "deposit-draft.json").write_bytes(as_json(metadata))
    (out / "SHA256SUMS").write_bytes(sums(attachments))
    (out / "MD5SUMS").write_bytes(sums(attachments, md5))
    replay_path = out / "replay.log"
    if not replay_path.exists():
        replay_path.write_bytes(replay_log)
    actual_files = {name: (out / name).read_bytes() for name in attachments}
    if ((out / "SHA256SUMS").read_bytes() != sums(actual_files)
            or (out / "MD5SUMS").read_bytes() != sums(actual_files, md5)):
        raise ValueError(f"Attachment manifest mismatch for {slug}")
    print(f"{slug}: {len(files)} ZIP entries; SHA-256 {digest(attachments[zip_name])}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", help="Optional executable for replay against pinned local mathlib")
    parser.add_argument("--lean-path", help="LEAN_PATH containing pinned mathlib and dependencies")
    parser.add_argument("--tectonic", help="Optional Tectonic executable for replay of the archived TeX")
    parser.add_argument("--paper", choices=PAPERS, help="Build only one paper")
    args = parser.parse_args()
    if bool(args.lean) != bool(args.lean_path):
        parser.error("--lean and --lean-path must be supplied together")
    prefix = "NeuralNetworkResearch/"
    for slug in ([args.paper] if args.paper else PAPERS):
        commit = PAPERS[slug]["commit"]
        tracked = {name[len(prefix):] for name in git("ls-tree", "-r", "--name-only", commit, "--", prefix)
                   .decode().splitlines() if name.startswith(prefix)}
        build(slug, tracked, args.lean, args.lean_path, args.tectonic)
