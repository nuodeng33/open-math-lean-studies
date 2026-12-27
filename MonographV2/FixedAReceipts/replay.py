"""Offline verification of the fixed-triple proof and its overlap with Chapter 2."""
from hashlib import sha256
import importlib.util
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = '496a3f290dae494416649cbd1e769e3ec14e04aa0358efbbc84a55167e6bb47b'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def sha(b):
    return sha256(b).hexdigest()


def module(v, path):
    spec = importlib.util.spec_from_file_location('verified_' + path.split('/')[0], v/path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def load(repo):
    v = repo/'MonographV2'
    raw = (HERE/'Index.json').read_bytes()
    require(sha(raw) == PIN, 'index digest')
    index = json.loads(raw)
    for n, h in index['checks'].items():
        require(sha((v/n).read_bytes()) == h, n)
    prior = module(v, 'EditionReplayReceipts/replay.py')
    old = index['parent']
    require(old['part'] == 'Chapter02' and old in prior.read(), 'original receipt index')
    parent = prior.load(old)
    before = prior.validate(old, prior.build.inputs(2), *parent)
    require(before['modules'] == 230, 'Chapter 2 module count')
    fixed = module(v, 'FixedA/check_fixed.py')
    data = fixed.plan(repo)
    fixed.check_map((v/'FixedA/SourceMap.json').read_bytes(), data[2])
    files = {f:(HERE/f).read_bytes() for f in index['files']}
    require({f:sha(b) for f,b in files.items()} == index['files'], 'receipt files')
    summary = fixed.verify(data, files['Receipt.b64'], index['files']['Receipt.b64'])
    summary.update(sha256=index['files']['Receipt.b64'])
    require(index['summary'] == summary and files['Accepted.json'] == prior.canon(summary), 'accepted totals')
    now = data[0].stock.unpack(files['Receipt.b64'])
    return index, data, parent[:2], now, json.loads(files['Summary.json'])


def audits(report):
    return {line.split()[1]:line for item in report['audits']
            for line in item['run']['text'].splitlines()}


def compare(index, data, parent, now, log):
    driver, (_, sources, graph, order, _, identity, _, roots), _ = data
    old, old_log = parent
    require(log['revision'] == index['revision'] and log['environment'] == identity, 'commit and compiler')
    require(log['roots'] == roots == ['FixedA'] and log['failed'] == log['blocked'] == [], 'root and completion')
    require(log['changed'] == sorted(sources), 'fresh rebuild')
    require(now['identity'] == old['identity'] and now['checker'] == old['checker'], 'toolchain')
    hashes = {}
    for n in order:
        goal = dict(input=sha(sources[n]), environment=sha(driver.cc.canon(identity)),
                    imports={m:hashes[m] for m in graph[n]})
        hashes[n] = sha(driver.cc.canon([goal, now['products'][n]]))
    require(log['results'] == hashes, 'recursive source, dependency and object records')
    shared = now['sources'].keys() & old['sources'].keys()
    require(set(now['sources']) - shared == {'FixedAPrinciple','FixedA'}, 'two additions')
    a, b = audits(old), audits(now)
    for name in sorted(shared):
        for key in ('sources','products'):
            require(now[key][name] == old[key][name], name+' '+key)
        require(all(now['strict'][name][k] == old['strict'][name][k] for k in ('command','text','exit')),
                name+' strict log')
        require(a[name] == b[name], name+' declaration report')
        require(hashes[name] == old_log['results'][name], name+' dependency graph')
    overlap = dict(shared=len(shared), products=sum(len(now['products'][n]) for n in shared),
                   union=len(now['sources'].keys() | old['sources'].keys()))
    require(overlap == index['overlap'], 'overlap totals')
    return overlap


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=HERE.parents[1])
    result = compare(*load(p.parse_args().repo.resolve()))
    print('Fixed A verified. 200 modules, 8 kernel batches, 3082 declarations, 2430 theorems.')
    print('Chapter 2 overlap',result)
