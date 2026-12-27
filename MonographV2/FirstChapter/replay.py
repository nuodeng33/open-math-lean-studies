"""Offline checks for the two Chapter 1 endpoints. Run from any working directory."""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAME = 'FirstChapterResults'
AUDIT = 'FirstChapterInspect'
PARENT = 'MatrixCertificates.MultiplicationChartDimension'
NS = 'MultiplicationBudget.'
PIN = 'cae9ff4f8673d2eb4600a61e638a74c730de68b7bf7b847aafa229f6265413f5'
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}


def need(ok, label):
    if not ok:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def upstream(repo):
    v = repo/'MonographV2'
    spec = importlib.util.spec_from_file_location('book', v/'replay.py')
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    prior = json.loads((v/'EditionOne/Chapter01/sources.json').read_bytes())
    b = repo/'Monograph/Legacy4371/MatrixCertificates/MultiplicationChartDimension.lean'
    need(prior['modules'][PARENT] == PIN == sha(b.read_bytes()), 'parent source')
    current = json.loads((v/'Chapter03/Evidence/manifest.json').read_bytes())['modules'][PARENT]
    need(current['source'] == PIN and current['object'] ==
         '60e9c9daa04c15de4f321949f046743cf4ae783875bc54869e4bb434482131f8', 'same parent object')
    return driver, current, {PARENT:PIN}


def inspect(repo, folder=HERE):
    driver, parent, sources = upstream(repo)
    records = {}
    logs = {}
    for step in ('strict','kernel','audit'):
        m = AUDIT if step == 'audit' else NAME
        b = (folder/(m+'.'+step+'.log')).read_bytes()
        r = json.loads((folder/(m+'.'+step+'.json')).read_bytes())
        source = (folder/(m+'.lean')).read_bytes()
        need(r['exit'] == 0 and r['source'] == sha(source) and r['log'] == sha(b), step)
        need(driver.LEAN in r['compiler'] and 'version 4.37.1,' in r['compiler'] and
             r['mathlib'] == driver.MATHLIB, 'toolchain')
        cmd = ['lean',*driver.FLAGS]
        if step == 'strict':
            cmd += ['-o', NAME+'.olean', NAME+'.lean']
        elif step == 'kernel':
            cmd = ['leanchecker','-v',NAME]
        else:
            cmd += [AUDIT+'.lean']
        need(r['cmd'] == cmd, 'command '+step)
        records[step] = r
        logs[step] = b.decode()
    return verify(driver, parent, sources, folder, records, logs)


def verify(driver, parent, sources, folder, records, logs):
    child = records['strict']['object']
    for k,r in records.items():
        need(sha(logs[k].encode()) == r['log'] and r['exit'] == 0, k)
        need(not re.search(r'(?im)\b(?:warning|error|PANIC|sorryAx|ofReduce\w+)\b', logs[k]), k)
        if k == 'audit':
            need(r['parents'] == {NAME:child}, k)
        else:
            p = parent
            need(r['parents'] == {PARENT:p['object']} and child == r['object'] and
                 re.fullmatch('[a-f0-9]{64}', child), k)
    need(logs['kernel'].splitlines() == ['replaying '+NAME], 'kernel output')
    code = (folder/(NAME+'.lean')).read_text('utf8')
    probe = (folder/(AUDIT+'.lean')).read_text('utf8')
    need(not re.search(r'\b(?:axiom|admit|sorry|sorryAx|native_decide|ofReduce\w+)\b', code), NAME)
    need(set(driver.IMPORT.findall(code)) == {PARENT,'Mathlib.Analysis.Matrix.Normed','Mathlib.Topology.MetricSpace.Contracting'}, 'imports')
    named = [NS+s for s in ('Secants.row_norm', 'Secants.uniform_secant_inverse',
                             'Dimension.finite_real_cover_eliminates')]
    required = set(named)
    need(re.findall(r'(?m)^#print axioms (\S+)$',probe) == named and
         'for name in data.constNames do' in probe and 'collectAxioms name' in probe and
         'if let .axiomInfo' in probe, 'audit program')
    table, claims = driver.validate_audit(logs['audit'],[NAME])
    printed = re.findall(r"(?m)^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", logs['strict'])
    need(len(printed) == len(required) and {s for s,_ in printed} == required, 'strict endpoints')
    need(set(claims)==set(named) and required <= set(named) and
         all(set(xs) <= ALLOWED for xs in claims.values()), 'audit coverage')
    for name, ax in printed:
        need({a.strip() for a in ax.split(',')} == set(claims[name]), name)
    return dict(parent=PIN, parent_sources=sources, counts=table[NAME], endpoints=claims, records=records)


def checked(repo):
    actual = inspect(repo)
    need(actual == json.loads((HERE/'Index.json').read_bytes()), 'index')
    return actual


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo', type=Path, default=HERE.parents[1])
    a = checked(p.parse_args().repo.resolve())
    print('Secant inverse and finite real covers. Recorded declarations and theorems', *a['counts'])
