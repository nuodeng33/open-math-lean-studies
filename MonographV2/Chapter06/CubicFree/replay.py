"""Offline checks for the cubic-line endpoints. Run from any working directory."""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAME = 'CubicFreeLine'
AUDIT = 'CubicFreeInspect'
PARENT = 'Ch6Upper.CubicLineTails'
NS = 'Ch6Upper.CubicLine.FreeRows.'
PIN = '45c95b1203fa8258afa4fdd7276da53cd700626770ec89798c31169db484bfaa'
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
    need(sha((v/'Evidence/Upper/manifest.json').read_bytes()) == PIN, 'parent packet')
    packet = driver.read_packet('Upper')[0]
    deps = {m:sha(b) for m,b in driver.closure([PARENT])[1].items()}
    need(len(deps) == 125 and all(packet['sources'][k] == h for k,h in deps.items()), 'parent sources')
    return driver, packet, deps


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
            p = parent['objects'][PARENT]
            need(r['parents'] == {PARENT:p['object']} and child == r['object'] and
                 re.fullmatch('[a-f0-9]{64}', child), k)
    need(logs['kernel'].splitlines() == ['replaying '+NAME], 'kernel output')
    code = (folder/(NAME+'.lean')).read_text('utf8')
    probe = (folder/(AUDIT+'.lean')).read_text('utf8')
    need(not re.search(r'\b(?:axiom|admit|sorry|sorryAx|native_decide|ofReduce\w+)\b', code), NAME)
    need(set(driver.IMPORT.findall(code)) == {PARENT,'Mathlib.Analysis.Calculus.FDeriv.Add'}, 'imports')
    named = [NS+s for s in re.findall(r'(?m)^(?:theorem|lemma) (\w+)',code)]
    required = {NS+f'cubic{i}_{k}' for i in (6,7,8) for k in ('four_free','two_tails')}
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
    p.add_argument('--repo', type=Path, default=HERE.parents[2])
    a = checked(p.parse_args().repo.resolve())
    print('Cubic lines 32, 44 and 56. Recorded declarations and theorems', *a['counts'])
