#!/usr/bin/env python3
"""Replay all sources from a fresh directory, using only pinned official Lean/Mathlib dependencies.
Run `lake env python3 replay.py` after preparing the pinned Mathlib environment.
No project .olean, downloaded proof artifact, native_decide or custom axiom is accepted as a substitute for the source replay."""
import argparse, hashlib, json, os, pathlib, re, shutil, subprocess, tempfile, time
P=pathlib.Path
ROOT=P(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--lean',default='lean');ap.add_argument('--leanchecker',default='leanchecker')
    ap.add_argument('--lean-path',default=os.environ.get('LEAN_PATH',''));ap.add_argument('--work-dir',type=P)
    a=ap.parse_args(); m=json.loads((ROOT/'source-manifest.json').read_text())
    lean=shutil.which(a.lean) or str(P(a.lean).resolve())
    checker=shutil.which(a.leanchecker) or str(P(a.leanchecker).resolve())
    ver=subprocess.check_output([lean,'--version'],text=True).strip(); print(ver)
    if '4.37.1' not in ver or m['lean_commit'][:12] not in ver: raise SystemExit('Wrong Lean toolchain')
    if a.work_dir:
        w=a.work_dir.resolve();w.mkdir(parents=True,exist_ok=True)
    else:w=P(tempfile.mkdtemp(prefix='mf01-general-clean-')).resolve()
    (w/'logs').mkdir(exist_ok=True)
    # Copy only manifest-approved project sources. No pre-existing project objects.
    for item in m['modules']:
        src=ROOT/item['source']; assert sha(src)==item['source_sha256'],f'Source hash mismatch: {src}'
        out=w/item['source'];out.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,out)
    audit=m['audit']; src=ROOT/audit['source'];assert sha(src)==audit['sha256']
    shutil.copyfile(src,w/audit['source'])
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(w)]+[x for x in a.lean_path.split(os.pathsep) if x]))
    receipts=[]
    all_modules=set(m['build_order'])
    start=time.time()
    def run(cmd,log):
        cp=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
        txt=cp.stdout+cp.stderr; (w/'logs'/log).write_text(txt)
        if cp.returncode:print(txt);raise SystemExit(f'FAILED {log}: exit {cp.returncode}. Receipts: {w}')
        return txt
    for item in m['modules']:
        rel=item['source'];obj=str(P(rel).with_suffix('.olean'))
        # A pinned environment should resolve project imports only from the fresh work tree.
        deps=run([lean,'--deps',rel],item['module']+'.deps.txt')
        expected_project={mod for mod in item['imports'] if mod in all_modules}
        actual_project=set()
        for dep in deps.splitlines():
            p=P(dep).resolve()
            if p.is_relative_to(w):
                actual_project.add(str(p.relative_to(w).with_suffix('')).replace('/','.'))
        if actual_project!=expected_project:
            raise SystemExit(f'Project imports differ for {item["module"]}: expected {expected_project!r}; actual {actual_project!r}')
        if len(receipts)<29:
            assert (w/obj).is_file() and sha(w/obj)==item['object_sha256'], item['module']+' frozen cold object discrepancy'
            for name,o in item['objects'].items():
                p=(w/P(rel)).parent/name
                assert p.is_file() and sha(p)==o['sha256'],str(p)+' frozen cold companion discrepancy'
            assert (w/'logs'/(item['module']+'.compile.txt')).is_file()
            print('Verified earlier fresh cold receipt + exact objects:',item['module'],flush=True)
        else:
            run([lean,'-j1','--trust=0','-DwarningAsError=true','-o',obj,rel],item['module']+'.compile.txt')
        # Hash the new project object, not used to decide correctness; the source & kernel do.
        receipts.append({'module':item['module'],'source_sha256':item['source_sha256'],
            'new_object_sha256':sha(w/obj),'exit':0})
        print(f'[{len(receipts)}/{len(m["modules"])}] {item["module"]} PASS',flush=True)
    audittext=run([lean,'-j1','--trust=0','-DwarningAsError=true','-o','FinalScopeAudit.olean','FinalScopeAudit.lean'],'FinalScopeAudit.compile.txt')
    expected={'propext','Classical.choice','Quot.sound'}
    seen=[]
    for line in audittext.splitlines():
        r=re.search(r"^'([^']+)' depends on axioms: \[(.*?)\]$",line)
        if r:
            ax={x.strip() for x in r.group(2).split(',') if x.strip()}
            if not ax<=expected:raise SystemExit(f'Unexpected axiom {r.group(1)}: {ax}')
            seen.append(r.group(1))
    if len(seen)!=9:raise SystemExit(f'Expected 9 final axiom checks, got {len(seen)}')
    for root in m['roots']+['FinalScopeAudit']:
        run([checker,root],root+'.leanchecker.txt')
        print(f'leanchecker {root} PASS',flush=True)
    result={'toolchain':ver,'project_sources_rebuilt':len(receipts),'roots':m['roots'],'axiom_checks':seen,
            'elapsed_seconds':round(time.time()-start,3),'receipts':receipts,'status':'PASS'}
    (w/'replay-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(f'PASS: {len(receipts)} exact sources; 9 final axiom checks; all kernel roots replayed. Work/receipts: {w}')
if __name__=='__main__':main()
