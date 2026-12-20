#!/usr/bin/env bash
# Run with Bash from an already provisioned project (Lake deps/cache installed).
# The source and Lake lock files are supplied in the companion replay archive.
set -euo pipefail
cd -- "${1:-.}"
pos=D5/S3/Weil/ZetaLinear/PosIndex.lean
upper=D5/S3/Quantum/NormCompression/UpperBranchReduction.lean
sha256sum -c <<'HASHES'
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
b2d1937ef365a3602ee8efe5b475f3f6561231650982fb07533a8319fa17b5ca  lake-manifest.json
da90b8061cc12906e1c1c7e68d1510109adb4a2e762b2af09ec56e5871cc71c3  D5/S3/Weil/ZetaLinear/PosIndex.lean
c96c76849e08cc5b2fbb232fc40d6baac2a9457b7770285260d595b07000ba65  D5/S3/Quantum/NormCompression/UpperBranchReduction.lean
b6b2ab4015aa9ce52779d37d2463565313698536bccee2c7c8eff5afa603265e  ReplayAudit.lean
HASHES
version="$(lake env lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.35.0"* && "$version" == *eb6cafb7290e8bd5f2937522d8d804f58f02bafc* ]]
cache_rev="$(git -C .lake/packages/mathlib rev-parse HEAD)"
[[ "$cache_rev" == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]]
printf 'Mathlib: %s\n' "$cache_rev"
fresh="$(mktemp -d)"
trap 'rm -rf -- "$fresh"' EXIT
mkdir -p -- "$fresh/${pos%/*}" "$fresh/${upper%/*}"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  cd -- "$4"
  lean -o "$1/${2%.lean}.olean" "$2"
  lean -o "$1/${3%.lean}.olean" "$3"
  lean ReplayAudit.lean
' _ "$fresh" "$pos" "$upper" "$PWD" | tee "$fresh/output"
python3 - "$fresh/output" <<'PY'
import pathlib
import re
import sys
text = pathlib.Path(sys.argv[1]).read_text()
module = "D5.S3.Quantum.NormCompression.UpperBranchReduction"
for name in ("upper_three_columns", "r1_upper"):
    marker = re.escape(f"'{module}.{name}' depends on axioms:")
    matches = re.findall(marker + r"\s*\[([^\]]*)\]", text)
    if len(matches) != 1 or [x.strip() for x in matches[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit(f"Unexpected axiom output for {name}: {matches!r}")
PY
printf '%s\n' 'PASS: both theorem declarations use only the three standard axioms.'
