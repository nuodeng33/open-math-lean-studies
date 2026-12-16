#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c sources.sha256
lake exe cache get
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
while read -r digest file; do
    lean -j2 --trust=0 -o "$out/${file%.lean}.olean" "$file"
done < sources.sha256
