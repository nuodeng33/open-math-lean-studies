"""Odd orthogonal rank. Actual tensor derivatives and trace reconstruction."""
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
ODDLIE=["KSFinalOddSwap","KSFinalOddToggle","KSFinalOddBracket","KSFinalOddFilter","KSFinalOddPair","KSFinalOddExtract","KSFinalOddExchange","KSFinalOddLengths","KSFinalOddRigidity","KSFinalOddTensor","KSFinalOddDiagonal","KSFinalOddWeight","KSFinalOddParity","KSFinalOddSlots","KSFinalOddDetect","KSFinalOddCasimir","KSFinalOddGrade","KSFinalOddRewire","KSFinalOddCoefficient","KSFinalOddTrace","KSFinalOddInternal","KSFinalOddGram","KSFinalOddGramMixed","KSFinalOddReversion","KSFinalOddVolume","KSFinalOddEndpoint","KSFinalOddLieCheck"]
FOLDERS={"KSFinalExterior":".","KSFinalScale":".","KSFinalPeriod":".","KSFinalParity":".","KSFinalSpin":".","KSFinalObserve":".","KSFinalWords":".","KSFinalFormula":".","KSFinalDimension":".","KSFinalBands":".","KSFinalFamily":".","KSFinalSigns":".","KSFinalCentralizer":".","KSFinalTrace":".","KSFinalExtract":".","KSFinalNorm":".","KSFinalThirtyTwo":".","KSFinalSeparation":".","KSFinalFrame":".","KSFinalAssemble":".","KSFinalEvenBasis":"Power","KSFinalEvenTrace":"Power","KSFinalNondeg":"Power","KSFinalDecode":".","KSFinalEncode":".","KSFinalProjection":".","KSFinalRetraction":".","KSFinalTensor":".","KSFinalComponents":".","KSFinalPowers":".","KSFinalTransfer":".","KSFinalAction":"Power","KSFinalActAlt":"Power","KSFinalSkew":"Power","KSFinalFilter":"Power","KSFinalSpectrum":"Power","KSFinalProjector":"Power","KSFinalMask":"Power","KSFinalAdjoint":"Power","KSFinalResponse":"Power","KSFinalCup":"Power","KSFinalForm":"Power","KSFinalOmega":"Power","KSFinalDetect":"Power","KSFinalRead":"Power","KSFinalIdentify":"Power","KSFinalModel":"Power","KSFinalRegular":"Power","KSFinalInverse":"Power","KSFinalInvariant":"Power","KSFinalCoordinates":"Power","KSFinalAlternating":"Power","KSFinalFourForm":"Power","KSFinalCircle":"Power","KSFinalVisible":"Power","KSFinalInternal":"Power","KSFinalTriple":"Sharp","KSFinalWitness":"Sharp","KSFinalDegree":"Sharp","KSFinalAmplified":"Sharp","KSFinalTransport":"Sharp","KSFinalCost":"Sharp","KSFinalMeasured":"Sharp","KSFinalFlatten":"Sharp","KSFinalSharp":"Sharp","KSFinalCompanion":"Sharp","KSFinalResidual":"Sharp","KSFinalCostLaw":"Sharp","KSFinalRight":"Sharp","KSFinalBivector":"Sharp","KSFinalSupply":"Sharp","KSFinalFourSigns":"Sharp","KSFinalExact":"Sharp","KSFinalAdjTrace":"Ambient","KSFinalReverse":"Ambient","KSFinalCenterTrace":"Ambient","KSFinalMultiplicity":"Ambient","KSFinalAxisSigns":"Ambient","KSFinalOddSwap":"OddLie","KSFinalOddToggle":"OddLie","KSFinalOddBracket":"OddLie","KSFinalOddFilter":"OddLie","KSFinalOddPair":"OddLie","KSFinalOddExtract":"OddLie","KSFinalOddExchange":"OddLie","KSFinalOddLengths":"OddLie","KSFinalOddRigidity":"OddLie","KSFinalGShape":"General","KSFinalGBracket":"General","KSFinalGClosed":"General","KSFinalGOpen":"General","KSFinalGJets":"General","KSFinalGLayers":"General","KSFinalGGeneration":"General","KSFinalGCoordinates":"General","KSFinalGChart":"General","KSFinalGRecovery":"General","KSFinalGDomain":"General","KSFinalGChartNorm":"General","KSFinalGFrames":"General","KSFinalGArrays":"General","KSFinalOddTensor":"OddLie","KSFinalOddDiagonal":"OddLie","KSFinalOddWeight":"OddLie","KSFinalOddParity":"OddLie","KSFinalOddSlots":"OddLie","KSFinalOddDetect":"OddLie","KSFinalOddCasimir":"OddLie","KSFinalOddGrade":"OddLie","KSFinalOddRewire":"OddLie","KSFinalOddCoefficient":"OddLie","KSFinalOddTrace":"OddLie","KSFinalOddInternal":"OddLie","KSFinalOddGram":"OddLie","KSFinalOddGramMixed":"OddLie","KSFinalOddReversion":"OddLie","KSFinalOddVolume":"OddLie","KSFinalOddEndpoint":"OddLie","KSFinalOddLieCheck":"OddLie"}
MODULES=list(FOLDERS)
CHECKS={}
ODDLIEAUDIT=["KSFinal.OddLie.propEq","KSFinal.OddLie.propEq.refl","KSFinal.OddLie.propEq.trans","KSFinal.OddLie.propEq.mem","KSFinal.OddLie.propEq.mul_left","KSFinal.OddLie.propEq.mul_right","KSFinal.OddLie.shuffled","KSFinal.OddLie.insert_letter","KSFinal.OddLie.erase_letter","KSFinal.OddLie.toggle","KSFinal.OddLie.mem_toggle","KSFinal.OddLie.toggle_cons","KSFinal.OddLie.toggle_letters","KSFinal.OddLie.toggle_word","KSFinal.OddLie.pair_word","KSFinal.OddLie.lieClosed","KSFinal.OddLie.stable","KSFinal.OddLie.commute_word","KSFinal.OddLie.bracket_word","KSFinal.OddLie.bracket_closed","KSFinal.OddLie.signs","KSFinal.OddLie.chooseSign","KSFinal.OddLie.choose_val","KSFinal.OddLie.along","KSFinal.OddLie.along_cons","KSFinal.OddLie.along_val","KSFinal.OddLie.part","KSFinal.OddLie.part_eigen","KSFinal.OddLie.along_mem","KSFinal.OddLie.part_mem","KSFinal.OddLie.generator_square","KSFinal.OddLie.double_ad","KSFinal.OddLie.conjugate","KSFinal.OddLie.conjugate_mem","KSFinal.OddLie.pairLabels","KSFinal.OddLie.pairLabels_eq","KSFinal.OddLie.pairLabels_injective","KSFinal.OddLie.word_pairs","KSFinal.OddLie.isolate","KSFinal.OddLie.isolate_mem","KSFinal.OddLie.isolate_word","KSFinal.OddLie.wordSpace","KSFinal.OddLie.skew","KSFinal.OddLie.two","KSFinal.OddLie.even","KSFinal.OddLie.in_words","KSFinal.OddLie.words_le","KSFinal.OddLie.two_le","KSFinal.OddLie.skew_le","KSFinal.OddLie.expand","KSFinal.OddLie.extract","KSFinal.OddLie.exchange_card","KSFinal.OddLie.propagate","KSFinal.OddLie.swap_word","KSFinal.OddLie.level","KSFinal.OddLie.fill","KSFinal.OddLie.level_two","KSFinal.OddLie.toggle_count","KSFinal.OddLie.overlap","KSFinal.OddLie.new_level","KSFinal.OddLie.length_two","KSFinal.OddLie.length_six","KSFinal.OddLie.induct_six","KSFinal.OddLie.rigidity","KSFinal.OddLie.rotations_in","KSFinal.OddLie.stable_of_pairs","KSFinal.OddLie.maximal","KSFinal.OddLie.injective_on_skew","KSFinal.OddLie.pure","KSFinal.OddLie.Mixed","KSFinal.OddLie.D","KSFinal.OddLie.E","KSFinal.OddLie.Dval","KSFinal.OddLie.Eval","KSFinal.OddLie.kernelD","KSFinal.OddLie.closedD","KSFinal.OddLie.swap_blocks","KSFinal.OddLie.independent","KSFinal.OddLie.Dcomm","KSFinal.OddLie.Dzero","KSFinal.OddLie.Ezero","KSFinal.OddLie.turn","KSFinal.OddLie.diagonal","KSFinal.OddLie.detected","KSFinal.OddLie.stableD","KSFinal.OddLie.mixed","KSFinal.OddLie.recover","KSFinal.OddLie.wt","KSFinal.OddLie.wt_even","KSFinal.OddLie.coefficient","KSFinal.OddLie.cancel","KSFinal.OddLie.jump","KSFinal.OddLie.jump_mem","KSFinal.OddLie.jump_jump","KSFinal.OddLie.reindex","KSFinal.OddLie.count_two","KSFinal.OddLie.certificate","KSFinal.OddLie.no_odd","KSFinal.OddLie.sites","KSFinal.OddLie.shifted","KSFinal.OddLie.sites_odd","KSFinal.OddLie.missing","KSFinal.OddLie.slot_turn","KSFinal.OddLie.set_shift","KSFinal.OddLie.clear_shift","KSFinal.OddLie.zero_entry","KSFinal.OddLie.odd_detect","KSFinal.OddLie.odd_recover","KSFinal.OddLie.eigen","KSFinal.OddLie.casimir","KSFinal.OddLie.cast_pair","KSFinal.OddLie.separate","KSFinal.OddLie.casimir_val","KSFinal.OddLie.casimir_word","KSFinal.OddLie.rest","KSFinal.OddLie.target_ne","KSFinal.OddLie.rest_mem","KSFinal.OddLie.cut","KSFinal.OddLie.cut_mem","KSFinal.OddLie.cut_word","KSFinal.OddLie.grade","KSFinal.OddLie.cut_grade","KSFinal.OddLie.cut_fixes","KSFinal.OddLie.Mat","KSFinal.OddLie.Op","KSFinal.OddLie.rankOne","KSFinal.OddLie.rankOne_val","KSFinal.OddLie.rankOne_neg","KSFinal.OddLie.rankOne_self","KSFinal.OddLie.shuffle","KSFinal.OddLie.shuffle_rankOne","KSFinal.OddLie.shuffleMap","KSFinal.OddLie.shuffle_map","KSFinal.OddLie.component","KSFinal.OddLie.component_flip","KSFinal.OddLie.component_self","KSFinal.OddLie.component_mem","KSFinal.OddLie.component_trace","KSFinal.OddLie.conjugate_double","KSFinal.OddLie.component_shuffle","KSFinal.OddLie.two_sign","KSFinal.OddLie.offdiag","KSFinal.OddLie.component_pair","KSFinal.OddLie.traceProj","KSFinal.OddLie.traceProj_val","KSFinal.OddLie.traceProj_two","KSFinal.OddLie.traceProj_range","KSFinal.OddLie.traceProj_fix","KSFinal.OddLie.recover_casimir","KSFinal.OddLie.traceProj_dual","KSFinal.OddLie.traceProj_zero","KSFinal.OddLie.traceSolution","KSFinal.OddLie.traceProj_solves","KSFinal.OddLie.traceProj_unique","KSFinal.OddLie.pure_trace","KSFinal.OddLie.pure_casimir","KSFinal.OddLie.pure_grades","KSFinal.OddLie.nondeg","KSFinal.OddLie.pairBack","KSFinal.OddLie.pairBack_val","KSFinal.OddLie.gram_injective","KSFinal.OddLie.gramEquiv","KSFinal.OddLie.readBack","KSFinal.OddLie.readBack_eval","KSFinal.OddLie.readBack_natural","KSFinal.OddLie.dot","KSFinal.OddLie.dot_nondeg","KSFinal.OddLie.restricted","KSFinal.OddLie.recoverMap","KSFinal.OddLie.recoverMap_eval","KSFinal.OddLie.unrestricted_odd","KSFinal.OddLie.even_sign","KSFinal.OddLie.signed_reverse","KSFinal.OddLie.even_reverse","KSFinal.OddLie.negative","KSFinal.OddLie.from_adjoint","KSFinal.OddLie.vectors","KSFinal.OddLie.volume_grade","KSFinal.OddLie.vectors_axes","KSFinal.OddLie.readGrade","KSFinal.OddLie.inside","KSFinal.OddLie.intrinsicD","KSFinal.OddLie.decode","KSFinal.OddLie.rotation","KSFinal.OddLie.rotation_val","KSFinal.OddLie.outside"]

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
    assert len(set(wants)) == len(wants) == 150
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
    assert ls == set(ODDLIE), ls ^ set(ODDLIE)
    print('mathlib',PINS['mathlib'])
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    with tempfile.TemporaryDirectory(prefix='ksfinal_oddlie_') as tmp:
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
            if name in CHECKS or name == 'KSFinalOddLieCheck':
                print(result,flush=True,end='')
                declared=re.findall(r"^#print axioms ([\w.']+)",body.decode(),re.M)
                if name in CHECKS:
                    digest=sha256('\n'.join(sorted(declared)).encode()).hexdigest()
                    assert [len(declared),digest]==CHECKS[name],name
                else:
                    assert declared==ODDLIEAUDIT
                check_audit(result,declared)
        print('Clean build PASS (local files)',flush=True)
        snapshot={p:sha256(p.read_bytes()).digest() for p in dest.rglob('*.olean')}
        inspect_paths(dest,env,lean)
        print('leanchecker --fresh KSFinalOddLieCheck',flush=True)
        print(run([checker,'--verbose','--fresh','KSFinalOddLieCheck'],dest,env).strip(),flush=True)
        assert all(sha256(p.read_bytes()).digest()==b for p,b in snapshot.items())
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
