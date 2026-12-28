"""Recheck the boundary Gram equivalence for the original refit test in Lean 4.37.1.

By default the 1080 external project modules are built in a fresh directory
from the pinned Git object. No worktree checkout or branch switch is needed.
A byte-pinned cache from two matching strict builds can also be used. In
both cases all local modules are rebuilt, and the entire imported environment
is replayed by leanchecker --fresh. Run this script without Python -O.
"""
from pathlib import Path
from hashlib import sha256
import sys, subprocess, os, re, tempfile, argparse, io, tarfile

REV = '0c7a1e67cf2924d5985c0183ab73cf4d4e392556'
MATH = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
ROOTS=('LogRank','PolygonXC','StructureCompetition')
by_pass=re.compile(rb'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|extern|ofReduceBool|ofReduceNat|sorryAx|run_cmd|run_tac)\b')
def graph(repo,roots):
    files={}
    output = subprocess.check_output(['git','-C',str(repo),'archive','--format=tar',REV]+[x+'/Lean/'+x for x in ROOTS])
    with tarfile.open(mode='r:',fileobj=io.BytesIO(output)) as tf:
        for entry in tf:
            if entry.isfile() and entry.name.endswith('.lean'):
                parts=entry.name[:-5].split('/')
                assert parts[0]==parts[2] and parts[1]=='Lean'
                files['.'.join(parts[2:])]=tf.extractfile(entry).read()
    active,order=set(),{}
    def visit(x):
        if x in order: return
        assert x not in active and x in files,x
        active.add(x)
        raw=files[x]
        assert not by_pass.search(raw),x
        for dep in re.findall(r'^(?:public )?import (?:all )?([a-zA-Z0-9_.]+)\s*$',raw.decode('utf8'),re.M):
            if dep.split('.')[0] in ROOTS:visit(dep)
        order[x]=raw
        active.remove(x)
    for x in roots:visit(x)
    return order

def tree_digest(files):
    manifest=''.join(f'{name} {sha256(raw).hexdigest()}\n' for name,raw in files.items())
    return sha256(manifest.encode()).hexdigest()

def fingerprints(base, modules):
    out={}
    for name in modules:
        f=Path(*name.split('.'))
        for suffix in ['.olean','.olean.private','.olean.server','.ir']:
            t=f.with_suffix(suffix)
            p=base/t
            if not p.exists():
                if suffix=='.olean': raise ValueError('missing '+name)
                continue
            out[t.as_posix()]=sha256(p.read_bytes()).hexdigest()
    return out

def table_digest(fs):
    return sha256(''.join(f'{f} {h}\n' for f,h in fs.items()).encode()).hexdigest()

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
import shutil, json

SOURCE_HASH='766c7ac499bd3dbb14f80fdce14872715f8d25aae6ccc9e88f030d574b2f0014'
CACHE_HASH='8114d4ae057e04b4949986fb0794dd4ff99e9db4ac09604de53d5ce213d73743'
ROOT=Path(__file__).resolve().parent
FLAGS=['--trust=0','-j1','-DwarningAsError=true']
ALLOWED={'propext','Classical.choice','Quot.sound'}
PARENTS={"WindowCore":"Window","WindowSpectrum":"Window","WindowTrace":"Window","HermiteJets":"Window","HermiteEval":"Window","HermiteUnique":"Window","HermitePole":"Window","TraceScalar":"Trace","TraceCoeff":"Trace","TraceJet":"Trace","TraceClear":"Trace","TraceDetect":"Trace","TraceLocal":"Trace","TraceWindow":"Trace","TraceFormula":"Trace","TraceRank":"Trace","TraceInput":"Trace","LetterStep":"Letter","LetterRatio":"Letter","LetterGram":"Letter","LetterDual":"Letter","LetterUpper":"Letter","LetterAxis":"Letter","LetterFit":"Letter","LetterSharp":"Letter"}
MODULES=list(PARENTS)+["GramChart","GramFamily","GramPlace","GramRead","GramPrice","GramTest","GramWindow","GramInterior","GramCombined","GramAudit"]
AUDITED=["BoundaryGram.stop","BoundaryGram.alive","BoundaryGram.inject","BoundaryGram.unit","BoundaryGram.half","BoundaryGram.torsion","BoundaryGram.shift_stop","BoundaryGram.specialization_nil","BoundaryGram.comp_matrix","BoundaryGram.cleared","BoundaryGram.restrict","BoundaryGram.center_idem","BoundaryGram.center_trace","BoundaryGram.reduce","BoundaryGram.cross","BoundaryGram.dot","BoundaryGram.orth","BoundaryGram.constant","BoundaryGram.contains","BoundaryGram.kills","BoundaryGram.trace_zero","BoundaryGram.pair","BoundaryGram.powers","BoundaryGram.small_trace","BoundaryGram.read_iff","BoundaryGram.unique_read","BoundaryGram.reading_spec","BoundaryGram.reading_eq","BoundaryGram.exact_pole","BoundaryGram.score_eq","BoundaryGram.pair_rows","BoundaryGram.refit_iff","BoundaryGram.one_signal","BoundaryGram.equivalent","BoundaryGram.band","BoundaryGram.empty_threshold","BoundaryGram.sum_modes","BoundaryGram.restore","BoundaryGram.score_restore","BoundaryGram.zero_moment","BoundaryGram.one_moment","BoundaryGram.monotone_one","BoundaryGram.gram_inside","BoundaryGram.anchored_gram","BoundaryGram.interior_read","BoundaryGram.anchored_score","BoundaryGram.unit_step","BoundaryGram.sharp_test","BoundaryGram.mem_entries","BoundaryGram.window_exact","BoundaryGram.covers_window","BoundaryGram.necessary","BoundaryGram.empty_window","TraceCost.Data.boundary","TraceCost.Data.upper","TraceCost.Input.bounds","TraceCost.Input.boundary_formula","OrderWindow.shifted_injective","OrderWindow.recover","LetterCost.fit_span","LetterCost.join_en","LetterCost.sharp","LogRank.NilTest.CoversFits.band","LogRank.NilTest.covers_empty","LogRank.NilTest.CoversFits.two_mem"]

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

def deps(repo,packages):
    p=subprocess.check_output(['git','-C',str(repo),'show',REV+':LogRank/Lean/lake-manifest.json'])
    out=[]
    for dep in json.loads(p)['packages']:
        if dep['type']=='path':continue
        assert dep['type']=='git'
        folder=packages/dep['name']
        rev=subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()
        assert rev==dep['rev'],dep['name']
        if dep['name']=='mathlib': assert rev==MATH
        lib=folder/'.lake/build/lib/lean'
        if not lib.is_dir():
            assert dep['name']=='Cli'
            continue
        assert all(not (lib/x).exists() for x in ROOTS)
        assert all(not (lib/(x+'.olean')).exists() for x in MODULES)
        out.append(lib)
    return out

def verify():
    ap=argparse.ArgumentParser()
    ap.add_argument('--repo',type=Path,default=ROOT.parents[2])
    ap.add_argument('--packages',type=Path,default=ROOT.parent/'Lean/.lake/packages')
    ap.add_argument('--cache',type=Path,help='optional original byte-matched build of external modules')
    op=ap.parse_args()
    repo=op.repo.resolve(strict=True)
    files=graph(repo,['LogRank.TagMinimum','LogRank.LiftSchedule'])
    assert len(files)==1080 and tree_digest(files)==SOURCE_HASH
    print('Pinned import',REV)
    print('Upstream 1080 source manifest',SOURCE_HASH)
    libraries=deps(repo,op.packages.resolve(strict=True))
    pref=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())
    ex='.exe' if sys.platform=='win32' else ''
    lean=pref/'bin'/('lean'+ex)
    checker=pref/'bin'/('leanchecker'+ex)
    version=subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
    assert 'version 4.37.1,' in version
    print(version)
    print('mathlib',MATH)
    with tempfile.TemporaryDirectory(prefix='cost_window_') as tmp:
        dest=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,*libraries,pref/'lib/lean'])),
                 LEAN_NUM_THREADS='1')
        if op.cache:
            base=op.cache.resolve(strict=True)
            stored=fingerprints(base,files)
            assert table_digest(stored)==CACHE_HASH
            for rel in stored:
                (dest/rel).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(base/rel,dest/rel)
            assert fingerprints(dest,files)==stored
            print('Pinned external objects copied from byte-matched builds',CACHE_HASH,flush=True)
        else:
            print('Recompiling 1080 external modules',*FLAGS,flush=True)
            for i,(name,data) in enumerate(files.items(),1):
                rel=Path(*name.split('.'))
                (dest/rel).parent.mkdir(parents=True,exist_ok=True)
                (dest/rel.with_suffix('.lean')).write_bytes(data)
                run([lean,*FLAGS,'-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                     '-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')],dest,env)
                if i%50==0 or i==len(files):print('Compiled',i,'external modules',flush=True)
        print('Recompiling local files',*FLAGS,flush=True)
        for name in MODULES:
            rel=name+'.lean'
            path=ROOT.parent/PARENTS[name] if name in PARENTS else ROOT
            body=(path/rel).read_bytes()
            assert not by_pass.search(body)
            print(name,sha256(body).hexdigest(),flush=True)
            (dest/rel).write_bytes(body)
            result=run([lean,*FLAGS,'-o',name+'.olean',rel],dest,env)
            if name=='GramAudit':
                print(result,flush=True,end='')
                check_audit(result)
        print('Clean build PASS (local files)',flush=True)
        names=list(files)+MODULES
        pre=fingerprints(dest,names)
        local=run([checker,'--verbose',*MODULES],dest,env)
        assert set(re.findall(r'^replaying (\S+)$',local,re.M))==set(MODULES)
        print('Local module replay PASS',len(MODULES),flush=True)
        print('leanchecker --fresh GramAudit',flush=True)
        print(run([checker,'--verbose','--fresh','GramAudit'],dest,env).strip(),flush=True)
        assert pre==fingerprints(dest,names)
        print('Kernel replay PASS',flush=True)

if __name__=='__main__':verify()
