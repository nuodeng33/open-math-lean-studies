"""Check or build the exact dependency graph for the Chapter 2 fixed-triple result."""
from graphlib import TopologicalSorter
from hashlib import sha256
import argparse
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
NAME = 'FixedA'
CORE = 'FixedAPrinciple'
NS = 'MultiplicationBudget.FixedA.'
CLAIMS = {CORE: ['principal_open_dense', 'general_of_ne_zero', 'fixed_general'],
          NAME: ['on_actual_open', 'actual_labels', 'fixed_triple']}
ORIGINAL = '5dd8b24f04780258c4708f453d7a896929acd1fbd9da2a0235fa137d2976a6d0'


def need(ok, label):
    if not ok:
        raise ValueError(label)


def sha(b):
    return sha256(b).hexdigest()


def plan(repo):
    path = repo/'MonographV2/EditionReplay/original.py'
    need(sha(path.read_bytes()) == ORIGINAL, 'edition replay driver')
    spec = importlib.util.spec_from_file_location('fixed_a_replay', path)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    # Run the original checks on all 230 archived modules before selecting a closure.
    _, src, graph, _, _, identity, _, _ = driver.inputs(2)
    need(len(src) == 230 and not src.keys() & CLAIMS.keys(), 'original inventory')
    for n in CLAIMS:
        raw = (HERE/(n+'.lean')).read_bytes()
        need(not driver.ed.UNSUPPORTED.search(raw.decode()), 'unsupported declaration')
        need(re.findall(r'(?m)^#print axioms (\S+)$', raw.decode()) ==
             [NS+s for s in CLAIMS[n]], 'named reports')
        src[n] = raw
    external, selected = set(), {}
    def visit(n):
        if n in selected:
            return
        body = src[n].decode()
        refs = set(driver.ed.IMPORT.findall(body))
        need(refs == set(driver.cc.chapter.IMPORT.findall(body)), n+' imports')
        local = sorted(refs.intersection(src))
        if n in graph:
            need(local == graph[n], n+' upstream edges')
        external.update(refs - src.keys())
        selected[n] = local
        for parent in local:
            visit(parent)
    visit(NAME)
    order = list(TopologicalSorter(selected).static_order())
    need(len(order) == 200 and order[-1] == NAME and CORE in order, '198 parents and two endpoints')
    need(all(x.split('.')[0] in driver.ed.EXTERNAL for x in external), 'unknown library')
    sources = {n:src[n] for n in order}
    # Give this graph a separate identifier. All five edition chapter counts are untouched.
    driver.ed.COUNTS = {**driver.ed.COUNTS, NAME: 200}
    inputs = NAME, sources, selected, order, sorted(external), identity, None, [NAME]
    manifest = dict(edition_driver=ORIGINAL, order=order, sources={m:sha(b) for m,b in sources.items()},
                    claims=CLAIMS, toolchain=identity, external=sorted(external))
    return driver, inputs, manifest


def check_map(source, manifest):
    expected = (json.dumps(manifest, indent=2, sort_keys=True)+'\n').encode()
    need(source == expected, 'source map')


def verify(bundle, raw, digest):
    driver, inputs, manifest = bundle
    need(sha(raw) == digest, 'receipt digest')
    record = driver.stock.unpack(raw)
    summary = driver.verify(inputs, record)
    need(summary['modules'] == len(manifest['sources']) == 200 and summary['roots'] == [NAME], 'inventory')
    for m in CLAIMS:
        text = record['strict'][m]['text']
        rows = re.findall(r"(?m)^'([^']+)' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)$", text)
        need(rows == [NS+s for s in CLAIMS[m]], m+' printed declarations')
    return summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=HERE.parents[1])
    p.add_argument('--bin',type=Path)
    p.add_argument('--packages',type=Path)
    p.add_argument('--jobs',type=int,choices=(1,2),default=2)
    p.add_argument('--sha')
    actions = p.add_mutually_exclusive_group()
    actions.add_argument('--write-map',action='store_true')
    actions.add_argument('--imports',action='store_true')
    actions.add_argument('--work',type=Path)
    actions.add_argument('--verify',type=Path)
    args = p.parse_args()
    repo = args.repo.resolve()
    bundle = plan(repo)
    driver, inputs, manifest = bundle
    path = HERE/'SourceMap.json'
    if args.write_map:
        path.write_bytes((json.dumps(manifest, indent=2, sort_keys=True)+'\n').encode())
    check_map(path.read_bytes(),manifest)
    if args.imports:
        print(*[m for m in inputs[4] if m.startswith('Mathlib.')],sep='\n')
    elif args.work:
        need(all(p and p.is_absolute() for p in [args.work,args.bin,args.packages]), 'absolute paths')
        need(not args.work.exists() and not args.work.resolve().is_relative_to(repo), 'new work area')
        driver.build(args, inputs)
        raw = (args.work/'Report/Receipt.b64').read_bytes()
        print(verify(bundle,raw,sha(raw)))
    elif args.verify:
        print(verify(bundle,args.verify.read_bytes(),args.sha))
    else:
        print('Checked inputs only.',len(inputs[3]),'modules,',len(list(driver.kernel.groups(inputs[3]))),
              'batches. Source map SHA256',sha(path.read_bytes()))


if __name__ == '__main__':
    main()
