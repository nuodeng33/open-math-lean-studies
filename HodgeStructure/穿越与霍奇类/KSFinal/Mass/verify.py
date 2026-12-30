"""Odd tensor contractions. Exact one-step loss and unrestricted rational determinant recovery."""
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
MASS=["KSFinalMsCoordinates","KSFinalMsAdjoint","KSFinalMsReset","KSFinalMsCompose","KSFinalMsExchange","KSFinalMsCounts","KSFinalMsPairBound","KSFinalMsLower","KSFinalMsBudget","KSFinalMsInvariant","KSFinalMsWitness","KSFinalMsEquality","KSFinalMsLeakage","KSFinalMsCountLoss","KSFinalMsExactLoss","KSFinalMsRational","KSFinalMsRelabel","KSFinalMsShorten","KSFinalMsTop","KSFinalMsChain","KSFinalMsRecover","KSFinalMsTopFixed","KSFinalMsProduct","KSFinalMsQuadratic","KSFinalMsStrict","KSFinalMsWitness65","KSFinalMsSuccessor","KSFinalMsPhase","KSFinalMsTransition","KSFinalMsThreshold","KSFinalMassCheck"]
FOLDERS={"KSFinalGShape":"General","KSFinalGBracket":"General","KSFinalGClosed":"General","KSFinalGOpen":"General","KSFinalGJets":"General","KSFinalGLayers":"General","KSFinalGGeneration":"General","KSFinalGCoordinates":"General","KSFinalGChart":"General","KSFinalGRecovery":"General","KSFinalGDomain":"General","KSFinalGChartNorm":"General","KSFinalGFrames":"General","KSFinalGArrays":"General","KSFinalMsCoordinates":"Mass","KSFinalMsAdjoint":"Mass","KSFinalMsReset":"Mass","KSFinalMsCompose":"Mass","KSFinalMsExchange":"Mass","KSFinalMsCounts":"Mass","KSFinalMsPairBound":"Mass","KSFinalMsLower":"Mass","KSFinalMsBudget":"Mass","KSFinalExterior":".","KSFinalScale":".","KSFinalPeriod":".","KSFinalParity":".","KSFinalSpin":".","KSFinalObserve":".","KSFinalWords":".","KSFinalFormula":".","KSFinalDimension":".","KSFinalBands":".","KSFinalFamily":".","KSFinalSigns":".","KSFinalCentralizer":".","KSFinalTrace":".","KSFinalExtract":".","KSFinalNorm":".","KSFinalThirtyTwo":".","KSFinalSeparation":".","KSFinalFrame":".","KSFinalAssemble":".","KSFinalEvenBasis":"Power","KSFinalEvenTrace":"Power","KSFinalNondeg":"Power","KSFinalDecode":".","KSFinalEncode":".","KSFinalProjection":".","KSFinalRetraction":".","KSFinalTensor":".","KSFinalComponents":".","KSFinalPowers":".","KSFinalTransfer":".","KSFinalAction":"Power","KSFinalActAlt":"Power","KSFinalSkew":"Power","KSFinalFilter":"Power","KSFinalSpectrum":"Power","KSFinalProjector":"Power","KSFinalMask":"Power","KSFinalAdjoint":"Power","KSFinalResponse":"Power","KSFinalCup":"Power","KSFinalForm":"Power","KSFinalOmega":"Power","KSFinalDetect":"Power","KSFinalRead":"Power","KSFinalIdentify":"Power","KSFinalModel":"Power","KSFinalRegular":"Power","KSFinalInverse":"Power","KSFinalInvariant":"Power","KSFinalCoordinates":"Power","KSFinalAlternating":"Power","KSFinalFourForm":"Power","KSFinalCircle":"Power","KSFinalVisible":"Power","KSFinalInternal":"Power","KSFinalTriple":"Sharp","KSFinalWitness":"Sharp","KSFinalDegree":"Sharp","KSFinalAmplified":"Sharp","KSFinalTransport":"Sharp","KSFinalCost":"Sharp","KSFinalMeasured":"Sharp","KSFinalFlatten":"Sharp","KSFinalSharp":"Sharp","KSFinalCompanion":"Sharp","KSFinalResidual":"Sharp","KSFinalCostLaw":"Sharp","KSFinalRight":"Sharp","KSFinalBivector":"Sharp","KSFinalSupply":"Sharp","KSFinalFourSigns":"Sharp","KSFinalExact":"Sharp","KSFinalAdjTrace":"Ambient","KSFinalReverse":"Ambient","KSFinalCenterTrace":"Ambient","KSFinalMultiplicity":"Ambient","KSFinalAxisSigns":"Ambient","KSFinalOddSwap":"OddLie","KSFinalOddToggle":"OddLie","KSFinalOddBracket":"OddLie","KSFinalOddFilter":"OddLie","KSFinalOddPair":"OddLie","KSFinalOddExtract":"OddLie","KSFinalOddExchange":"OddLie","KSFinalOddLengths":"OddLie","KSFinalOddRigidity":"OddLie","KSFinalOddTensor":"OddLie","KSFinalOddDiagonal":"OddLie","KSFinalOddWeight":"OddLie","KSFinalOddParity":"OddLie","KSFinalOddSlots":"OddLie","KSFinalOddDetect":"OddLie","KSFinalMsInvariant":"Mass","KSFinalMsWitness":"Mass","KSFinalMsEquality":"Mass","KSFinalMsLeakage":"Mass","KSFinalMsCountLoss":"Mass","KSFinalMsExactLoss":"Mass","KSFinalMsRational":"Mass","KSFinalMsRelabel":"Mass","KSFinalMsShorten":"Mass","KSFinalMsTop":"Mass","KSFinalMsChain":"Mass","KSFinalMsRecover":"Mass","KSFinalMsTopFixed":"Mass","KSFinalMsProduct":"Mass","KSFinalMsQuadratic":"Mass","KSFinalMsStrict":"Mass","KSFinalMsWitness65":"Mass","KSFinalMsSuccessor":"Mass","KSFinalMsPhase":"Mass","KSFinalMsTransition":"Mass","KSFinalMsThreshold":"Mass","KSFinalMassCheck":"Mass"}
MODULES=list(FOLDERS)
CHECKS={}
MASSAUDIT=["KSFinal.Mass.Tensors","KSFinal.Mass.Index","KSFinal.Mass.put","KSFinal.Mass.move","KSFinal.Mass.occurrences","KSFinal.Mass.dot","KSFinal.Mass.size","KSFinal.Mass.occ_sum","KSFinal.Mass.occ_sumQ","KSFinal.Mass.single_slot","KSFinal.Mass.move_sum","KSFinal.Mass.diagonal","KSFinal.Mass.total_diagonal","KSFinal.Mass.dot_comm","KSFinal.Mass.dot_sub","KSFinal.Mass.dot_sum","KSFinal.Mass.dot_scale","KSFinal.Mass.size_nonneg","KSFinal.Mass.size_zero","KSFinal.Mass.put_adj","KSFinal.Mass.move_adj","KSFinal.Mass.bracket","KSFinal.Mass.difference","KSFinal.Mass.allMoves","KSFinal.Mass.exchange","KSFinal.Mass.exchange_size","KSFinal.Mass.reset","KSFinal.Mass.fibre","KSFinal.Mass.contract","KSFinal.Mass.reset_first","KSFinal.Mass.reset_last","KSFinal.Mass.reset_twice","KSFinal.Mass.in_fibre","KSFinal.Mass.self_reset","KSFinal.Mass.contract_reset","KSFinal.Mass.sum_reset","KSFinal.Mass.compose","KSFinal.Mass.units","KSFinal.Mass.same_slot","KSFinal.Mass.other_slot","KSFinal.Mass.pairEnergy","KSFinal.Mass.contribution","KSFinal.Mass.swap_blocks","KSFinal.Mass.fixed","KSFinal.Mass.move_sum'","KSFinal.Mass.exchange_rule","KSFinal.Mass.cost","KSFinal.Mass.cost_identity","KSFinal.Mass.delta","KSFinal.Mass.occ_delta","KSFinal.Mass.occ_update","KSFinal.Mass.mask","KSFinal.Mass.compareAfter","KSFinal.Mass.move_mask","KSFinal.Mass.move_split","KSFinal.Mass.disparity","KSFinal.Mass.imbalance","KSFinal.Mass.excess","KSFinal.Mass.pairTerm","KSFinal.Mass.pair_bound","KSFinal.Mass.floorTerm","KSFinal.Mass.tangent","KSFinal.Mass.touch","KSFinal.Mass.row_bound","KSFinal.Mass.total_tangent","KSFinal.Mass.aggregate","KSFinal.Mass.oddSupport","KSFinal.Mass.lower_moves","KSFinal.Mass.tensor_cost","KSFinal.Mass.tail_positive","KSFinal.Mass.some_pair","KSFinal.Mass.rot","KSFinal.Mass.move_weighted","KSFinal.Mass.rotation_fixed","KSFinal.Mass.slotOp","KSFinal.Mass.slot_fixed","KSFinal.Mass.vanish_pair","KSFinal.Mass.support","KSFinal.Mass.odd_cost","KSFinal.Mass.balanced","KSFinal.Mass.move_source","KSFinal.Mass.opposing","KSFinal.Mass.forced","KSFinal.Mass.mask_vanish","KSFinal.Mass.pair_sharp","KSFinal.Mass.row_exact","KSFinal.Mass.aggregate_exact","KSFinal.Mass.equal_cost","KSFinal.Mass.deficient","KSFinal.Mass.leakagePair","KSFinal.Mass.leakage","KSFinal.Mass.reset_count","KSFinal.Mass.only_low","KSFinal.Mass.low_deficient","KSFinal.Mass.leak_row","KSFinal.Mass.leak_reduce","KSFinal.Mass.pairCount","KSFinal.Mass.pair_count","KSFinal.Mass.pair_count_if","KSFinal.Mass.count_low","KSFinal.Mass.leakage_exact","KSFinal.Mass.forced_output","KSFinal.Mass.twenty_one","KSFinal.Mass.vanishing","KSFinal.Mass.rational_step","KSFinal.Mass.relabel","KSFinal.Mass.update_relabel","KSFinal.Mass.relabel_move","KSFinal.Mass.relabel_fixed","KSFinal.Mass.send_two","KSFinal.Mass.prep","KSFinal.Mass.suffix","KSFinal.Mass.reset_suffix","KSFinal.Mass.reset_relabel","KSFinal.Mass.first","KSFinal.Mass.relabel_first","KSFinal.Mass.atHead","KSFinal.Mass.head_move","KSFinal.Mass.head_twice","KSFinal.Mass.first_sum","KSFinal.Mass.first_move","KSFinal.Mass.first_scale","KSFinal.Mass.first_fixed","KSFinal.Mass.topAlternating","KSFinal.Mass.used_axes","KSFinal.Mass.top_injective","KSFinal.Mass.reset_swap","KSFinal.Mass.alt_entry","KSFinal.Mass.top_alt","KSFinal.Mass.point","KSFinal.Mass.reaches","KSFinal.Mass.descend","KSFinal.Mass.all_lengths","KSFinal.Mass.alternate_inj","KSFinal.Mass.propagate_value","KSFinal.Mass.one_line","KSFinal.Mass.reductions","KSFinal.Mass.line_closed","KSFinal.Mass.recover_line","KSFinal.Mass.top_word","KSFinal.Mass.top_count","KSFinal.Mass.top_off","KSFinal.Mass.top_fixed","KSFinal.Mass.volume","KSFinal.Mass.volume_alt","KSFinal.Mass.volume_nonzero","KSFinal.Mass.front","KSFinal.Mass.back","KSFinal.Mass.attach","KSFinal.Mass.attach_nonzero","KSFinal.Mass.left_right","KSFinal.Mass.head_update","KSFinal.Mass.tail_update","KSFinal.Mass.occ_parts","KSFinal.Mass.attach_move","KSFinal.Mass.attach_fixed","KSFinal.Mass.inversePair","KSFinal.Mass.inversePair_move","KSFinal.Mass.inversePair_fixed","KSFinal.Mass.inversePair_balanced","KSFinal.Mass.inversePair_ne","KSFinal.Mass.attach_constant","KSFinal.Mass.strict_touch","KSFinal.Mass.strict_row","KSFinal.Mass.optimal_iff","KSFinal.Mass.concrete_witness","KSFinal.Mass.first_strict","KSFinal.Mass.occ_prep","KSFinal.Mass.occ_relabel","KSFinal.Mass.deficient_after","KSFinal.Mass.branch_exists","KSFinal.Mass.first_source","KSFinal.Mass.relabel_balanced","KSFinal.Mass.early","KSFinal.Mass.complete_block","KSFinal.Mass.wrap","KSFinal.Mass.nextLevel","KSFinal.Mass.nextCount","KSFinal.Mass.next_parameters","KSFinal.Mass.balanced_law","KSFinal.Mass.strict_iff","KSFinal.Mass.law","KSFinal.Mass.rank21","KSFinal.Mass.volume_power","KSFinal.Mass.rank21_both"]

def run(cmd, cwd, env):
    p=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True,
                     encoding='utf8',errors='replace')
    if p.returncode:
        print(p.stdout,p.stderr,flush=True)
        raise RuntimeError('command failed '+str(cmd[0])+' '+str(p.returncode))
    return p.stdout+p.stderr

def check_audit(txt, declared):
    seen=set()
    for name,raw in re.findall(r"^'([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",txt,re.M):
        assert name not in seen,name
        assert {x.strip() for x in raw.split(',') if x.strip()}<=ALLOWED, (name,raw)
        seen.add(name)
    assert seen==set(declared),seen^set(declared)
    print('Axiom audit PASS:',len(seen),'declarations',flush=True)


def inspect_paths(dest, env, lean):
    # This read-only observer is run separately. No theorem imports it.
    body = (ROOT/'PATHS.txt').read_bytes()
    wants = re.findall(r"^  proofChain env \x60\x60([\w.']+) \x60\x60([\w.']+)$",body.decode(),re.M)
    assert len(set(wants)) == len(wants) == 151
    print('Inspector', sha256(body).hexdigest(), flush=True)
    (dest/'Inspect.lean').write_bytes(body)
    out = run([lean,*FLAGS,'Inspect.lean'],dest,env)
    print(out.rstrip(), flush=True)
    got = [s.split(' -> ') for s in out.splitlines() if ' -> ' in s]
    assert [(p[0],p[-1]) for p in got] == wants
    print('Proof term paths PASS:',len(got),flush=True)


def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--packages',type=Path,default=ROOT.parent.parent/'Lean/.lake/packages')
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
    ls={m.stem for m in ROOT.glob('KSFinal*.lean')}
    assert ls == set(MASS), ls ^ set(MASS)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_mass_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name.replace('.','/')+'.lean'
            folder=ROOT.parent/FOLDERS[name]
            body=(folder/rel).read_bytes()
            (dest/rel).parent.mkdir(parents=True,exist_ok=True)
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',rel[:-5]+'.olean',rel],dest,env)
            if name in CHECKS or name == 'KSFinalMassCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==MASSAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalMassCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalMassCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
