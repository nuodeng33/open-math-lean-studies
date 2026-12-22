"""Cross-check the executable Lean menu solver and the historical Python algorithms."""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DRIVER = 'StructureCompetition/CubicArithmetic/Driver.lean'
if not __debug__:
    raise RuntimeError('assertions must be enabled')
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT.parent))
import check_cubic
from cubic_menu import Cubic

def run_once(cases, mode, flags):
    data = ''.join(' '.join(map(str, row))+'\n' for row in cases)
    out = subprocess.run(['lake','env','lean','--trust=0','--run',DRIVER,*flags,mode],
                         input=data, text=True, encoding='utf-8', capture_output=True, cwd=ROOT)
    if out.returncode or out.stderr:
        raise RuntimeError(f'{out.returncode}: {out.stderr[-800:]} {out.stdout[-800:]}')
    results = out.stdout.splitlines()
    assert len(results)==len(cases), (len(results), len(cases))
    return results

def run(cases, mode):
    original = run_once(cases, mode, [])
    dyadic = run_once(cases, mode, ['--dyadic'])
    for row,a,b in zip(cases,original,dyadic):
        assert a == b, (row,mode,a,b)
    return original

def fmt(values):
    return 'none' if values is None else ' '.join(str(int(x)) for x in values)

def main():
    cases = [(n,t,b,w) for n in [*range(1,11),14,21] for t in (1,2)
             for b in (Q(1,9),Q(1,3),Q(1,2),Q(1),Q(2))
             for w in (Q(0),Q(1,20),Q(1,6),Q(1,3),Q(1,2))]
    results = run(cases,'--audit')
    edges = ends = 0
    budget = []
    checks = []
    for row,out in zip(cases,results):
        n,t,b,w = row
        tool = Cubic(*row)
        menu = list(tool.menu())
        # Independent direct comparisons and unrestricted shortest paths.
        edges += check_cubic.check(*row)
        ends += n+1
        expected = [fmt(menu), ''.join('1' if tool.end(p) else '0' for p in range(n+1)),
                    ''.join('1' if tool.edge(p,q) else '0' for q in range(n+1) for p in range(q))]
        assert out.split('\t') == expected, (row,out,expected)
        for limit in (len(menu)-1,len(menu)):
            budget.append((*row,limit))
            checks.append(fmt(tool.menu(limit)))
    more = [(64,2,'1/16','0'), (64,2,'1/8','0'), (64,2,'1/8','1/50'),
            (4000,2,'1/64','1/100'),(1000000,2,'1/1000','1/100'),
            (1000000,1,'1/1000000','1/1000')]
    # A rational-height equality and its two neighbors.
    extra = [(9,2,'1/11',Q(14,33)+delta) for delta in (0,-Q(1,10**18),Q(1,10**18))]
    edge_cases = run(extra, '--audit')
    # T={0,5,6,7,8,9}. For edge (0,5), the block lengths (1,4)
    # give mass exactly one at 14/33. No tolerance band for equality.
    index05 = sum(range(5))
    threshold_bits = [entry.split('\t')[2][index05] for entry in edge_cases]
    assert threshold_bits == ['1', '0', '1'], threshold_bits
    expected = checks + [fmt(Cubic(*row).menu()) for row in more+extra]
    actual = run(budget+more+extra,'--batch')
    for row,ans,ref in zip(budget+more+extra,actual,expected):
        assert ans == ref,(row,ans,ref)
    assert edges == 27800 and len(cases) == 600
    print(json.dumps(dict(comparators=["recursive","dyadic"], games=len(cases), endpoints=ends, edges=edges,
        limits=len(budget), threshold_bits=threshold_bits, more=actual[len(budget):],
        outputs_sha256=hashlib.sha256(('\n'.join(results+actual+edge_cases)+'\n').encode()).hexdigest()),
        indent=2))

if __name__=='__main__':
    main()
