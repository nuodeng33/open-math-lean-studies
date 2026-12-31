"""Six-coordinate source thresholds and two near-top exterior coefficient checks.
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
BASE={"RectCapBound":"65ea5cfe9d6b38ecc1637542f4985b4883a3176f46df34bfd515b3a52c5595e7","RectCapExact":"28a5a856ad0d60e04655df4bb947890c500cc8a80fd8ede44d7a4e9ebc703b7a","SymCostOrbit":"48c071f96e46fcfd671471362d82fc93c30b486e38c272614ff27f26334531d9","SymCostSingle":"62114937e1f23218b6808d470686942b739f3ddc63391122c18b4ff1af7e1075","SymCostColumn":"94b0d6a7d3839fac9232d8e4800264c4d5dd080873edc21a602a48cda092cfc9","SymCostRound":"cb560ca3849721b8b5f6bd01d0028cd648444e08ab095cbb5c36bc813217d1ce","SymCostLower":"e0fc75a87bd0eca39ce77dfbd9e21c0e11ec1c5cc8964512f644162faf3fa1f0","SymCostBlocks":"633712ba8ac99c7625d946992530b6b06715669b65083d07a80e88e1c4a58011","SymCostExact":"c4bbf4737cec9b638a54fdbcaa4e03a04a09a4fb8302afaef9afc139c6ea1935","SymCostSix":"5a94400ce3bd6a3cace26f4a61bb39c35f848a31e4f50a21e17756e91b55e2ff","SymCostWeyl":"c7551e3848faaa393ea41c054745d22b20ff82f83a56f198878a7fe203ad1dc3","SymCostCounts":"e02ee6ef875acd0d43144d35214853a1a2ba382fb0b2da1bbe76e4c3ef987d77","SymCostFill":"824ccfb20556bc6fafea458ec3e22f0084011c3267d744095d2e8d6d6fb95143","SymCostWeylExact":"8c87b2b748a351d698fe94df86390b3c83bf213304de5ed08d99a40b8691626e","SymCostTariff":"435755c228195cb48d9c499f0adf0bf417167d2e870d6dd7da88aecc6a59e1b6","SymCostMany":"1113cdc28e7487f9692988b801ee7f5772934fb247bb2293b4cd901af95fd06f","SymCostContinuous":"9e583ede249b676ed201f1d41ec44bcf61572c5d1ddef15dd2f5601148e73545","SymCostSparse":"0feb6c50fe55f53575e44bf1b9475c03e5dc277e97844eaba091234ac968baae","SymCostBand":"29041966c36b42bd7befd1bdc76bb8f0a5f3a1729c08af174533c581406a5bae","SymCostTransfer":"4ecccdf6ff05927b5d3afeab6167f2056f4682fa337470fb4be8c50eaaacb613","SymCostCorner":"30ccf2b01c81eaadd714e47eb6912697382016ea4483837fb0290738b16de087","SymCostHyper":"4d52f7e1872967287e1b5e51e17f174a9451790fd764ab25c3178be0c7f1e33c","SymCostMajority":"a5ec0953a5f732ea1bddca949ac6626922e80a83925ab4583eb664106849d971","SymCostCommon":"ac72b71650e728eb18c71dacfb875de227045c195b6e716529d73a9bd02a0355"}
MODULES=["SymSixCharge","SymSixSnap","SymSixLevels","SymSixResidual","SymSixSymmetry","SymSixBounds","SymSixActions","SymSixPool","SymSixCosts","SymSixLower","SymSixSeed","SymSixLabels","SymSixExamples","SymSixExact","SymSixTrace","SymSixColours","SymSixCross","SymSixOffsets","SymSixSpectrum","SymSixSingleton","SymSixRepair","SymSixRestriction","SymSixEquality","SymSixWitness","SymSixFinal","SymSixAudit"]
AUDITED=["SymCost.hold","SymCost.bonus","SymCost.bonus_total","SymCost.score_bonus","SymCost.charge_corner","SymCost.six_charge","SymCost.row_capacity","SymCost.aligned","SymCost.Central","SymCost.Plain","SymCost.Spike","SymCost.Residual","SymCost.aligned_sign","SymCost.aligned_unique","SymCost.reflect","SymCost.face_pair","SymCost.noncentral_bound","SymCost.constant_zero","SymCost.sweep_linear","SymCost.flip_vector","SymCost.scale_vector","SymCost.choose_side","SymCost.level_sweep","SymCost.one_limit","SymCost.pair_limit","SymCost.two_limit","SymCost.Three","SymCost.opposite_card","SymCost.pair_bound","SymCost.central_opposite","SymCost.two_nonsingle","SymCost.residual_two","SymCost.three_count","SymCost.three_mirror","SymCost.three_one","SymCost.three_restrict","SymCost.three_pair","SymCost.third_site","SymCost.twin_bound","SymCost.residual_size","SymCost.residual_charge","SymCost.High","SymCost.Rise","SymCost.Fall","SymCost.unique_high","SymCost.excludes_both","SymCost.rise_spike","SymCost.single_neg","SymCost.spike_sign","SymCost.single_noncentral","SymCost.aligned_move","SymCost.high_move","SymCost.central_neg","SymCost.central_move","SymCost.single_move","SymCost.residual_move","SymCost.residual_neg","SymCost.Uniform","SymCost.population","SymCost.mem_population","SymCost.same_card","SymCost.homogeneous_count","SymCost.centre_count","SymCost.rising_count","SymCost.spike_count","SymCost.residual_orbit","SymCost.part_size","SymCost.by_parts","SymCost.summed_charge","SymCost.basic_charge","SymCost.little_charge","SymCost.grade_charge","SymCost.SixBounds","SymCost.pool_bounds","SymCost.LexMin","SymCost.floor_zero","SymCost.floor_one","SymCost.floor_two","SymCost.floor_three","SymCost.common_zero","SymCost.common_one","SymCost.common_two","SymCost.common_three","SymCost.all_central","SymCost.firstHalf","SymCost.Seed","SymCost.Seed.sum","SymCost.Seed.read","SymCost.Possible","SymCost.seed_supply","SymCost.combine_seed","SymCost.WithRows","SymCost.with_sum","SymCost.seed_with","SymCost.seed_coverage","SymCost.flanks","SymCost.oddLevels","SymCost.Closed","SymCost.closed_centre","SymCost.closed_flanks","SymCost.closed_odd","SymCost.flank_size","SymCost.odd_size","SymCost.compMap","SymCost.with_labels","SymCost.from_labels","SymCost.use_zero","SymCost.rows_two","SymCost.use_two","SymCost.rows_three","SymCost.use_three","SymCost.rows_four","SymCost.use_four","SymCost.rows_five","SymCost.use_five","SymCost.Sharp","SymCost.copies_four","SymCost.optimum_zero","SymCost.optimum_one","SymCost.optimum_two","SymCost.optimum_three","SymCost.repeated_prices","SymCost.ThreePerm","SymCost.ThreePerm.indices","SymCost.ThreePerm.sign","SymCost.ThreePerm.inversions","SymCost.ThreePerm.signs","SymCost.ThreePerm.complete","SymCost.ThreePerm.fixed","SymCost.ThreePerm.digit","SymCost.ThreePerm.accept","SymCost.ThreePerm.traceTerm","SymCost.ThreePerm.tiny","SymCost.ThreePerm.countRows","SymCost.ThreePerm.alternating","SymCost.ThreePerm.blockTrace","SymCost.ThreePerm.blockSign","SymCost.ThreePerm.colours","SymCost.ThreePerm.colourForm","SymCost.ThreePerm.blockProduct","SymCost.ThreePerm.blockProduct_eq","SymCost.ThreePerm.sixfold","SymCost.ThreePerm.twofold","SymCost.ThreePerm.sumFormula","SymCost.ThreePerm.two_count","SymCost.ThreePerm.three_count","SymCost.ThreePerm.numerator","SymCost.PermSix","SymCost.crossing","SymCost.six_permutation_sum","SymCost.cross_floor","SymCost.when_straight","SymCost.when_crossed","SymCost.Defect","SymCost.defect_window","SymCost.omissions_three","SymCost.omissions_one","SymCost.alphaSix","SymCost.deltaSix","SymCost.exceptionalWord","SymCost.inversionsSix","SymCost.trivial_word","SymCost.crossing_word","SymCost.word_selection","SymCost.inversion_pair","SymCost.correction","SymCost.no_correction","SymCost.plus_offset","SymCost.minus_offset","SymCost.nearTriple","SymCost.nearSingle","SymCost.near_values","SymCost.near_positive","SymCost.mixedShape","SymCost.sideCount","SymCost.mixed_indices","SymCost.near_cases","SymCost.lowerHit","SymCost.lower_hit_iff","SymCost.first_hole","SymCost.second_hole","SymCost.later_hit","SymCost.positives","SymCost.positive_flip","SymCost.represent","SymCost.single_signs","SymCost.site_sum","SymCost.site_charge","SymCost.extreme_plain","SymCost.extreme_even","SymCost.entry","SymCost.times","SymCost.first_card","SymCost.cycle_sum","SymCost.entry_size","SymCost.site_balance","SymCost.site_need","SymCost.site_floor","SymCost.Restricted","SymCost.no_other","SymCost.pure_cases","SymCost.small_pool","SymCost.class_one","SymCost.class_three","SymCost.class_seven","SymCost.endRow","SymCost.opposed","SymCost.split_row","SymCost.binary_max","SymCost.all_signs_sat","SymCost.sat_restricted","SymCost.separation","SymCost.OnlySingle","SymCost.flank_rows","SymCost.firstThree","SymCost.binary_one","SymCost.binary_two","SymCost.almost","SymCost.binary_three","SymCost.binary_four","SymCost.base_restricted","SymCost.three_restricted","SymCost.seven_restricted","SymCost.RestrictedSharp","SymCost.six_switch","SymCost.copies_binary","SymCost.binary_five","SymCost.seven_rows","SymCost.many_binary","SymCost.two_binary","SymCost.five_binary","SymCost.all_prices","SymCost.initial_prices"]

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
    assert len(set(wants)) == len(wants) == 93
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
    ap.add_argument('--range-base',type=Path,default=ROOT.parent/'SymRange')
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
    with tempfile.TemporaryDirectory(prefix='symsix_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in [*BASE,*MODULES]:
            rel=name.replace('.','/')+'.lean'
            body=((args.range_base if name in ['SymCostMany','SymCostContinuous','SymCostSparse','SymCostBand','SymCostTransfer','SymCostCorner','SymCostHyper','SymCostMajority','SymCostCommon'] else args.base if name in BASE else ROOT)/rel).read_bytes()
            if name in BASE:
                assert sha256(body).hexdigest()==BASE[name], name
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name=='SymSixAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (base and local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Additional module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh SymSixAudit',flush=True)
        print(run([checker,'--verbose','--fresh','SymSixAudit'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
