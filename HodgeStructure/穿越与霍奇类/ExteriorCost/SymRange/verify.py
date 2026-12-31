"""Orbit thresholds, arbitrary bounded measurements and the exact balanced capacity.
Rebuild from source with pinned packages. No geometric hypotheses as axioms.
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
BASE={"RectCapBound":"65ea5cfe9d6b38ecc1637542f4985b4883a3176f46df34bfd515b3a52c5595e7","RectCapExact":"28a5a856ad0d60e04655df4bb947890c500cc8a80fd8ede44d7a4e9ebc703b7a","SymCostOrbit":"48c071f96e46fcfd671471362d82fc93c30b486e38c272614ff27f26334531d9","SymCostSingle":"62114937e1f23218b6808d470686942b739f3ddc63391122c18b4ff1af7e1075","SymCostColumn":"94b0d6a7d3839fac9232d8e4800264c4d5dd080873edc21a602a48cda092cfc9","SymCostRound":"cb560ca3849721b8b5f6bd01d0028cd648444e08ab095cbb5c36bc813217d1ce","SymCostLower":"e0fc75a87bd0eca39ce77dfbd9e21c0e11ec1c5cc8964512f644162faf3fa1f0","SymCostBlocks":"633712ba8ac99c7625d946992530b6b06715669b65083d07a80e88e1c4a58011","SymCostExact":"c4bbf4737cec9b638a54fdbcaa4e03a04a09a4fb8302afaef9afc139c6ea1935","SymCostSix":"5a94400ce3bd6a3cace26f4a61bb39c35f848a31e4f50a21e17756e91b55e2ff","SymCostWeyl":"c7551e3848faaa393ea41c054745d22b20ff82f83a56f198878a7fe203ad1dc3","SymCostCounts":"e02ee6ef875acd0d43144d35214853a1a2ba382fb0b2da1bbe76e4c3ef987d77","SymCostFill":"824ccfb20556bc6fafea458ec3e22f0084011c3267d744095d2e8d6d6fb95143","SymCostWeylExact":"8c87b2b748a351d698fe94df86390b3c83bf213304de5ed08d99a40b8691626e","SymCostTariff":"435755c228195cb48d9c499f0adf0bf417167d2e870d6dd7da88aecc6a59e1b6"}
MODULES=["SymCostMany","SymCostContinuous","SymCostSparse","SymCostBand","SymCostTransfer","SymCostCorner","SymCostHyper","SymCostMajority","SymCostCommon","SymCostExtrema","SymCostEqual","SymCostAttain","SymCostTelescoping","SymCostCentre","SymCostOdd","SymCostOptimal","SymRangeAudit"]
AUDITED=["SymCost.joint_split","SymCost.shade","SymCost.shade_split","SymCost.small_group","SymCost.no_small_group","SymCost.orbit_many","SymCost.Band","SymCost.band_exact","SymCost.band_shrink","SymCost.strict_spread","SymCost.gap_spread","SymCost.rounded_band","SymCost.thin","SymCost.thin_rows","SymCost.count_sparse","SymCost.sparse_band","SymCost.many_necessary","SymCost.row_light","SymCost.list_mass","SymCost.add_large","SymCost.all_widths","SymCost.sign_replacement","SymCost.continuous_ten","SymCost.continuous_pair","SymCost.Point","SymCost.cloud","SymCost.cloud_iff","SymCost.cloud_size","SymCost.cloud_flip","SymCost.score","SymCost.sweep","SymCost.score_flip","SymCost.score_sum","SymCost.vector_sum","SymCost.corner_score","SymCost.to_corner","SymCost.stratum","SymCost.split_union","SymCost.stratum_card","SymCost.room","SymCost.benefit","SymCost.hypergeometric","SymCost.Elite","SymCost.winners","SymCost.positive_part","SymCost.winner_mass","SymCost.no_tie","SymCost.half_winners","SymCost.winner_bound","SymCost.sweep_bound","SymCost.Common","SymCost.target_charge","SymCost.all_charge","SymCost.total_uses","SymCost.dimension_bound","SymCost.saturated_count","SymCost.saturated_grade","SymCost.elite_3","SymCost.elite_5","SymCost.six_unrestricted","SymCost.ten_unrestricted","SymCost.totals","SymCost.score_symm","SymCost.same_side","SymCost.totals_zero","SymCost.totals_charge","SymCost.totals_vector","SymCost.active_sum","SymCost.active_size","SymCost.assemble","SymCost.sharp_six","SymCost.sharp_decade","SymCost.level","SymCost.residue","SymCost.next_residue","SymCost.count_gap","SymCost.residue_jump","SymCost.tail","SymCost.tail_jump","SymCost.room_sum","SymCost.centre","SymCost.first_centre","SymCost.second_centre","SymCost.room_product","SymCost.centre_zero","SymCost.centre_pos","SymCost.centre_even","SymCost.centre_odd","SymCost.room_middle","SymCost.next_odd","SymCost.move_even","SymCost.centre_step","SymCost.move_odd","SymCost.IsTop","SymCost.top_side","SymCost.top_value","SymCost.nearestOdd","SymCost.attains_top","SymCost.elite_all","SymCost.midVolume","SymCost.midPower","SymCost.midpoint_card","SymCost.midpoint_value","SymCost.peak_grade","SymCost.peak_exact"]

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
    assert len(set(wants)) == len(wants) == 68
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent/'Lean/.lake/packages')
    ap.add_argument('--base',type=Path,default=ROOT.parent/'SymCost')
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
        assert all(not (lib/(m.replace('.','/')+'.olean')).exists() for m in [*BASE,*MODULES])
        libraries.append(lib)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='symrange_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in [*BASE,*MODULES]:
            rel=name.replace('.','/')+'.lean'
            body=((args.base if name in BASE else ROOT)/rel).read_bytes()
            if name in BASE:
                assert sha256(body).hexdigest()==BASE[name], name
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='SymRangeAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (base and local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Additional module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh SymRangeAudit',flush=True)
        print(run([checker,'--verbose','--fresh','SymRangeAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
