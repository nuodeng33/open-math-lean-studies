"""Clean one-module compilation, target enumeration and axiom allowlist."""
from pathlib import Path
import argparse
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TARGETS = ('bit_spec', 'two_candidates', 'degrees', 'first_iff', 'second_iff',
           'simultaneous_iff', 'triples_iff')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    args = parser.parse_args()
    filename = 'LocalConvexity.lean'
    src = (HERE / filename).read_text(encoding='utf-8')
    if re.findall(r'^theorem (\w+)', src, re.M) != list(TARGETS):
        raise SystemExit('target list needs review')
    if re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b', src):
        raise SystemExit('forbidden token')
    with TemporaryDirectory() as d:
        Path(d, filename).write_bytes(src.encode())
        version = subprocess.check_output([args.lean, '--version'], cwd=d, encoding='utf-8')
        if 'version 4.37.1,' not in version or '6be762c4573d467cf3159beda61a8e74cc269a36' not in version:
            raise SystemExit('unexpected toolchain ' + version)
        print(version.strip())
        result = subprocess.run([args.lean, '--trust=0', '-o', 'LocalConvexity.olean', filename],
                                cwd=d, encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end='')
        result.check_returncode()
        lines = result.stdout.splitlines()
        if len(lines) != len(TARGETS):
            raise SystemExit('unexpected diagnostic or missing axiom output')
        for target, line in zip(TARGETS, lines):
            match = re.fullmatch(r"'MF25\.LocalConvexity\.(\w+)' depends on axioms: \[([^]]*)\]", line)
            if not match or match[1] != target or not set(match[2].split(', ')) <= ALLOWED:
                raise SystemExit('unexpected target/axioms: ' + line)
        if not Path(d, 'LocalConvexity.olean').is_file():
            raise SystemExit('object missing')


if __name__ == '__main__':
    main()
