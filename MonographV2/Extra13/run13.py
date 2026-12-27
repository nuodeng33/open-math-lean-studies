"""Select and replay the remaining thirteen systems using the existing ExtraIndex driver."""
import argparse
import base64
import zlib
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CASES = (109, 155, 157, 158, 159, 160, 161, 162, 178, 180, 182, 186, 188)
DRIVER = '39b0aec2c4c97968efbd95516cafcbb215f89aff1492f1f77e86f4ce668a8db0'
DECODER = 'fefc6820691bc7edadda3f8d7623c6c88b9a59f8e24da3c12ad4563986b5f431'


def need(ok, label):
    if not ok:
        raise ValueError(label)


def digest(raw):
    return sha256(raw).hexdigest()


def acquire(path, expected):
    need(digest(path.read_bytes().replace(b'\r\n', b'\n')) == expected, path)
    spec = importlib.util.spec_from_file_location('extra13_' + path.stem, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def prepare(repo):
    root = repo/'MonographV2/ExtraIndex'
    # ExtraIndex/build.py uses a local absolute import. Keep its binding local.
    previous = sys.modules.get('replay')
    decoder = acquire(root/'replay.py', DECODER)
    sys.modules['replay'] = decoder
    try:
        driver = acquire(root/'build.py', DRIVER)
    finally:
        if previous is None:
            del sys.modules['replay']
        else:
            sys.modules['replay'] = previous
    c, pins, files, deps, goals = driver.setup(repo)
    index = json.loads((root/'Index.json').read_bytes())
    claims = {str(i): index['claims'][str(i)] for i in CASES}
    wanted = {s['theorem']: s['module'] for group in claims.values() for s in group}
    need(len(wanted) == 15, '13 systems and two overlapping proofs')
    selected = set(wanted.values())
    for name in reversed(files):
        if name in selected:
            selected.update(deps[name])
    src, parents, printed = [{n: d[n] for n in files if n in selected} for d in (files, deps, goals)]
    need(len(src) == 176 and sum(map(len, src.values())) == 3124328, 'dependency closure')
    need({g: m for m in src for g in printed[m] if g.startswith(decoder.NS)} == wanted, 'claim mismatch')
    external = sorted({m for s in src.values() for m in c.IMPORT.findall(s.decode()) if m not in src})
    need(len(external) == 4 and all(m.startswith('Mathlib.') for m in external), 'external imports')
    for name, data in src.items():
        need(digest(data) == index['sources'][name], name)
    sources = {n: dict(sha256=digest(src[n]), imports=parents[n], goals=printed[n]) for n in src}
    plan = dict(index=decoder.INDEX, archive=decoder.ZIP, driver=DRIVER, review=index['original_archive'],
                pins=pins, external=external, order=list(src), sources=sources, claims=claims)
    return driver, (c, pins, src, parents, printed), plan


def serialized(data):
    return (json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2)+'\n').encode()


def check_map(data, plan):
    need(data == serialized(plan), 'SourceMap.json differs')


def check_record(inputs, raw, sha):
    driver, args, plan = inputs
    c = args[0]
    need(sha == digest(raw), 'receipt digest')
    record = c.unpack(raw)
    canonical = json.dumps(record, ensure_ascii=False, separators=(',', ':'), sort_keys=True).encode()
    need(zlib.decompress(base64.b64decode(raw, validate=True)) == canonical, 'receipt encoding')
    need(list(args[2]) == plan['order'] == record['order'], 'module order')
    total, proofs = driver.verify(args, record)
    return dict(receipt=sha, source_map=digest(serialized(plan)), systems=sorted(plan['claims']),
                modules=len(plan['order']), declarations=total, theorems=proofs, commands=len(record['logs']),
                audits=len(record['probes']), kernels=sum(k.startswith('Kernel') for k in record['logs']),
                endpoints=[s['theorem'] for entries in plan['claims'].values() for s in entries])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=HERE.parents[1])
    p.add_argument('--bin', type=Path)
    p.add_argument('--packages', type=Path)
    p.add_argument('--sha')
    actions = p.add_mutually_exclusive_group()
    actions.add_argument('--write-map', action='store_true')
    actions.add_argument('--imports', action='store_true')
    actions.add_argument('--output', type=Path)
    actions.add_argument('--verify', type=Path)
    a = p.parse_args()
    inputs = prepare(a.repo.resolve())
    driver, args, plan = inputs
    path = HERE/'SourceMap.json'
    if a.write_map:
        path.write_bytes(serialized(plan))
    check_map(path.read_bytes(), plan)
    if a.imports:
        print(*plan['external'], sep='\n')
    elif a.output or a.verify:
        if a.output:
            driver.build(args, a.output, a.packages, a.bin)
            raw = (a.output/'Receipt.b64').read_bytes()
            result = check_record(inputs, raw, digest(raw))
            (a.output/'Report.json').write_bytes(serialized(result))
        else:
            result = check_record(inputs, a.verify.read_bytes(), a.sha)
        print('Verified', json.dumps(result, sort_keys=True))
    else:
        print('Source check only. 176 modules, 15 endpoints, 13 systems, map', digest(path.read_bytes()))


if __name__ == '__main__':
    main()
