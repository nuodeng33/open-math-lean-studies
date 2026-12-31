"""Exact costs for signed permutation orbits, exterior occupancy and contraction diagrams.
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
MODULES=["RectCapBound","RectCapExact","SymCostOrbit","SymCostSingle","SymCostColumn","SymCostRound","SymCostLower","SymCostBlocks","SymCostExact","SymCostSix","SymCostWeyl","SymCostCounts","SymCostFill","SymCostWeylExact","SymCostTariff","SymCostWires","SymCostFrontier","SymCostLedger","SymCostUse","SymCostSize","SymCostCMSize","SymCostJoint","SymCostTrade","SymCostPack","SymCostResults","SymCostAudit"]
AUDITED=["RectCap.balance","RectCap.feasible","RectCap.cut","RectCap.boxes","RectCap.pack","RectCap.limit","RectCap.tally","RectCap.single","RectCap.exactTest","RectCap.six","RectCap.lowest_six","RectCap.price","RectCap.lowest_ten","RectCap.integer_gap","RectCap.jump","SymCost.Vec","SymCost.fibre","SymCost.mem_fibre","SymCost.HasPerms","SymCost.HasSigns","SymCost.Single","SymCost.cut","SymCost.fibre_perm","SymCost.fibre_size","SymCost.fibre_transport","SymCost.combine","SymCost.combine_injective","SymCost.joint_placement","SymCost.perms_card","SymCost.two_cards","SymCost.choose_step","SymCost.choose_inside","SymCost.choose_positive","SymCost.three_size","SymCost.three_values","SymCost.count_both_signs","SymCost.binary_size","SymCost.exceptional","SymCost.orbit_single","SymCost.Bounded","SymCost.Light","SymCost.few_constant","SymCost.cost","SymCost.cost_entries","SymCost.score_limits","SymCost.baseline","SymCost.one_column","SymCost.many_columns","SymCost.many_counts","SymCost.Fits","SymCost.bounded_height","SymCost.gap_cost","SymCost.round_counts","SymCost.low_counts","SymCost.Price","SymCost.Supplies","SymCost.price_lower","SymCost.necessary","SymCost.peak","SymCost.light_neg","SymCost.light_peak","SymCost.light_one","SymCost.plus","SymCost.minus","SymCost.repeatRows","SymCost.adjust","SymCost.vector","SymCost.cost_append","SymCost.cost_replicate","SymCost.repeat_length","SymCost.repeat_cost","SymCost.repeat_light","SymCost.plus_light","SymCost.minus_light","SymCost.adjust_light","SymCost.vector_light","SymCost.plus_cost","SymCost.minus_cost","SymCost.adjust_cost","SymCost.recipe","SymCost.recipe_size","SymCost.recipe_light","SymCost.recipe_sum","SymCost.sufficient","SymCost.exact_supply","SymCost.balanced_price","SymCost.balanced_supply","SymCost.single_price","SymCost.first_supply","SymCost.small_impossible","SymCost.asymmetric_price","SymCost.threshold_six","SymCost.six_balanced","SymCost.six_pair","SymCost.six_sequence","SymCost.six_width","SymCost.Binary","SymCost.WeylRow","SymCost.Threshold","SymCost.neg_fibre","SymCost.opposite_sign","SymCost.fibre_pair","SymCost.binary_small","SymCost.mass","SymCost.occurrences","SymCost.mass_eq","SymCost.hits","SymCost.misses","SymCost.count_swap","SymCost.count_in_part","SymCost.block_count","SymCost.WeylWitness","SymCost.whole_tally","SymCost.to_boxes","SymCost.ten_two","SymCost.ten_one","SymCost.position","SymCost.position_lt","SymCost.position_inj","SymCost.visits","SymCost.slab","SymCost.slot_strict","SymCost.visits_size","SymCost.visits_in_range","SymCost.slot_count","SymCost.slot_capacity","SymCost.prefix_size","SymCost.prefix_partition","SymCost.sign_bin","SymCost.sign_perm","SymCost.elementary","SymCost.flip_row","SymCost.Plan","SymCost.plan","SymCost.plan_mass","SymCost.plan_supply","SymCost.build_weyl","SymCost.exact_weyl","SymCost.no_readout","SymCost.one_pair_capacity","SymCost.pair_price","SymCost.ten_small","SymCost.ten_single_exact","SymCost.ten_double_exact","SymCost.ten_triple_exact","SymCost.four_steps","SymCost.Cov","SymCost.Wires","SymCost.Label","SymCost.label_exists","SymCost.label_injective","SymCost.wires_bound","SymCost.tight_labels","SymCost.tight_hit","SymCost.tight_anti","SymCost.tight_single_copy","SymCost.Diagram","SymCost.first_gap","SymCost.two_slot_bound","SymCost.nine_lower","SymCost.five_lower","SymCost.seven_lower","SymCost.three_lower","SymCost.triple_impossible","SymCost.width_ledger","SymCost.no_wires","SymCost.one_covector","SymCost.seven_wires","SymCost.five_wires","SymCost.frontier","SymCost.Ledger","SymCost.sizeCost","SymCost.ledger_width","SymCost.signed_parity","SymCost.spare_cost","SymCost.ledger_bound","SymCost.ledger_exact","SymCost.ten_dimension","SymCost.ten_minima_single","SymCost.ten_minima_double","SymCost.Use","SymCost.inside","SymCost.inside_bounds","SymCost.block_equation","SymCost.orbital_difference","SymCost.orbital_bound","SymCost.two_levels","SymCost.no_double","SymCost.ledger","SymCost.width_min","SymCost.optimum_has_no_double","SymCost.exact_use","SymCost.size_exact","SymCost.Probe","SymCost.two_probes","SymCost.compensation","SymCost.probe_lower","SymCost.probe_witness","SymCost.probe_exact","SymCost.netCost","SymCost.grade","SymCost.count_level","SymCost.rigid_multiplicity","SymCost.rigid_grade","SymCost.Joint","SymCost.joint_minimum","SymCost.rowCharge","SymCost.local_charge","SymCost.cost_charge","SymCost.spare_double","SymCost.count_double","SymCost.trade_bound","SymCost.singles","SymCost.doubles","SymCost.block_row","SymCost.block_abs","SymCost.zero_sum","SymCost.packed","SymCost.packed_grade","SymCost.exact_segment","SymCost.ten_segment","SymCost.probe_and_supply","SymCost.pair_period","SymCost.odd_cut","SymCost.five_and_seven","SymCost.cm_six","SymCost.independent_ten","SymCost.sharp_ten","SymCost.front_gap"]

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
    assert len(set(wants)) == len(wants) == 77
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
    with tempfile.TemporaryDirectory(prefix='symcost_') as tmp:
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
            if name=='SymCostAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh SymCostAudit',flush=True)
        print(run([checker,'--verbose','--fresh','SymCostAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
