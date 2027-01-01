"""Proof replay for the odd operator, degree and rank estimates for tensor powers.
Use only pinned libraries and the local proofs plus their audit module.
"""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile

if not __debug__:
    raise SystemExit("Do not use Python -O.")
import argparse
PINS={"mathlib":"58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf","plausible":"a8bf4891aaf66ddc65658bd750547a9bf92d24e9","LeanSearchClient":"bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c","importGraph":"f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4","proofwidgets":"b73b2425e20b658d63cd5ae2ed30be6348834470","aesop":"ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2","Qq":"18f91fdfbd847b5caa9f53cab0431d61a070bb7e","batteries":"18769424d1fbdc9c879be31a1c59d2f3aa5622b1","Cli":"34f029c3662d55f9d83b8231c636030769aaa555"}
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
MODULES=["ThinChargeBase","ThinChargeJoin","ThinChargeSign","ThinChargeSplit","ThinChargePower","ThinChargeRank","ThinChargeFactor","ThinChargeOdd","ThinChargeNormalize","ThinChargeProjection","ThinChargeAtom","ThinChargeGrade","ThinChargeDegree","ThinChargeParity","ThinChargeMain","ThinChargeLef","ThinChargeNegative","ThinChargeReturn","ThinChargeEnd","ThinChargeAudit"]
AUDITED=["ThinCharge.Packet.model","ThinCharge.Packet.automatic","ThinCharge.Packet.factor_capacity","ThinCharge.Packet","ThinCharge.Packet.proj","ThinCharge.Packet.Good","ThinCharge.Packet.of_split","ThinCharge.Packet.weight","ThinCharge.Packet.graded_power","ThinCharge.Packet.from_lef","ThinCharge.Packet.inner_exists","ThinCharge.Packet.through","ThinCharge.Packet.Moves","ThinCharge.Packet.Moves.sum","ThinCharge.Packet.Moves.kr","ThinCharge.Packet.Moves.adj","ThinCharge.Packet.moves_id","ThinCharge.Packet.Moves.mul","ThinCharge.Packet.join","ThinCharge.Packet.join_proj","ThinCharge.Packet.join_dd","ThinCharge.Packet.join_pd","ThinCharge.Packet.join_dp","ThinCharge.Packet.join_ps","ThinCharge.Packet.Pure","ThinCharge.Packet.basis_pure","ThinCharge.Packet.pure_move","ThinCharge.Packet.Lef","ThinCharge.Packet.shift_pow","ThinCharge.Packet.inject_below","ThinCharge.Packet.Bounds","ThinCharge.Packet.all_powers","ThinCharge.Packet.from_odd","ThinCharge.Packet.first","ThinCharge.Packet.no_negative","ThinCharge.Packet.normalized","ThinCharge.Packet.odd_inner","ThinCharge.Packet.signOp","ThinCharge.Packet.sign_moves","ThinCharge.Packet.sign_self","ThinCharge.Packet.sign_invol","ThinCharge.Packet.sign_odd","ThinCharge.Packet.empty","ThinCharge.Packet.empty_good","ThinCharge.Packet.power","ThinCharge.Packet.good_power","ThinCharge.Packet.signed_step","ThinCharge.Packet.signed_adjoint","ThinCharge.Packet.residual_size","ThinCharge.Packet.orthogonal_sum","ThinCharge.Packet.complement_rank","ThinCharge.Packet.local_size","ThinCharge.Packet.rank_sum_bound","ThinCharge.Packet.columns","ThinCharge.Packet.pairing","ThinCharge.Packet.ghost_rank","ThinCharge.Packet.gram_split","ThinCharge.Packet.closed_rank","ThinCharge.Packet.adjoint_test","ThinCharge.Packet.pair_odd","ThinCharge.Packet.neg_kr","ThinCharge.Packet.kr_neg","ThinCharge.Packet.join_ss","ThinCharge.Packet.join_star","ThinCharge.Packet.join_sd","ThinCharge.Packet.join_sh","ThinCharge.Packet.join_adjoint","ThinCharge.Packet.join_split","ThinCharge.Packet.join_good"]

def run(cmd, cwd, env):
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt):
    seen=set()
    for name,raw in re.findall(r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(AUDITED),seen^set(AUDITED)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r'^  proofChain env \x60\x60([\w.]+) \x60\x60([\w.]+)$',body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 55
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,required=True)
    args=ap.parse_args()
    packages=args.packages.resolve(strict=True)
    libraries=[]
    for name,rev in PINS.items():
        folder=packages/name
        assert subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()==rev,name
        lib=folder/'.lake/build/lib/lean'
        if not lib.is_dir():
            assert name=='Cli'
            continue
        assert all(not (lib/(m.replace('.','/')+'.olean')).exists() for m in MODULES)
        libraries.append(lib)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='thin_charge_', dir=ROOT.parent) as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            body=(ROOT/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='ThinChargeAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh ThinChargeAudit',flush=True)
        print(run([checker,'--verbose','--fresh','ThinChargeAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
