#!/usr/bin/env python3
"""Offline replay against an already built Mathlib checkout. Standard Python 3.10+."""
from pathlib import Path
import argparse,hashlib,os,subprocess,json,re,sys,shutil

BASE=Path(__file__).resolve().parent
META=json.loads((BASE/'manifest.json').read_text(encoding='utf8'))
def check(b,msg):
    if not b:raise RuntimeError(msg)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def entries():
    for text in (BASE/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,p=text.split('  ',1)
        f=(BASE/p).resolve()
        check(f.is_relative_to(BASE),p)
        check(f.is_file() and digest(f)==h,'hash mismatch '+p)
        yield p
def verify_records():
    files=set(entries())
    print('Verified',len(files),'archived entries.')
    records=META['modules']
    for m,rec in records.items():
        check(digest(BASE/rec['source'])==rec['source_sha256'],m)
        for imp,ident in rec['local_import_sha256'].items():
            check(imp in records and records[imp]['source_sha256']==ident,m+' -> '+imp)
        for phase in ('strict','kernel'):
            if phase not in rec:continue
            r=rec[phase]
            check(r['exit']==0,m+' '+phase)
            f=BASE/r['log']
            check(digest(f)==r['log_sha256'],m+' '+phase+' log')
            if phase=='kernel':
                lines=f.read_text(encoding='utf8').splitlines()
                check('replaying '+m in lines,m+' replay missing')
                if r.get('method')=='LeanChecker.replayFromImports':
                    targets=r['explicit_targets']
                    check(m in targets and len(targets)==len(set(targets)) and 1<=len(targets)<=4,m+' target list')
                    check(lines==['replaying '+t for t in targets],m+' ordered replay targets')
                    driver='ExactReplayGroup.lean' if len(targets)>1 else 'ExactReplay.lean'
                    check(digest(BASE/driver)==r['driver_sha256'],m+' replay driver')
                elif r.get('method')=='Lean.Kernel.Environment.replay':
                    targets=r['explicit_targets']
                    check(2<=len(targets)<=8 and m in targets and len(targets)==len(set(targets)),m+' graph targets')
                    check(lines==['replaying '+t for t in targets],m+' ordered graph')
                    check(digest(BASE/'GraphReplay.lean')==r['driver_sha256']=='8265c8f945773e397f131fb853531340625a6fa8fcc75d06821da30863fb8e8a',m+' graph driver')
                    for idx,t in enumerate(targets):
                        z=META['modules'][t]
                        check(z['kernel']==r,t+' complete graph')
                        check(not set(z['local_import_sha256']).intersection(targets[idx:]),t+' import order')
                else:check(r.get('method','leanchecker -v')=='leanchecker -v',m+' replay method')
    print('Verified source identities, direct local imports and linked receipts.')
def run(cmd,work,env,log):
    log.parent.mkdir(exist_ok=True,parents=True)
    print('Running',Path(str(cmd[0])).name,cmd[-1],flush=True)
    with log.open('wb') as f:
        r=subprocess.run(list(map(str,cmd)),cwd=work,stdout=f,stderr=subprocess.STDOUT,env=env)
    check(r.returncode==0,'failed, inspect '+str(log))
    text=log.read_text(encoding='utf8')
    check(not re.search(r'(?m)^(?:.*?: )?(?:warning|error)(?:\([^)]*\))?:|^PANIC',text),'diagnostics '+str(log))
    return text

def audit_declarations(txt,expected):
    dec=[json.loads(s) for s in re.findall(r'(?m)^DECL (.+)$',txt)]
    prints=re.findall(r"(?m)^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",txt)
    mods={m:int(n) for m,n in re.findall(r'(?m)^MODULE (\S+) (\d+)$',txt)}
    check(set(mods)==set(expected),'module set changed')
    check(len(dec)==len(prints)==sum(mods.values())>0,'incomplete declaration audit')
    for row,(name,axs) in zip(dec,prints):
        check(name==row['name'],name)
        check(set(axs.replace(',',' ').split())==set(row['axioms'])<={'Classical.choice','Quot.sound','propext'},name)
    print('Verified',len(dec),'declaration and #print pairs.')
def verify_supplement():
    proof=META['scope']
    primary=META['modules'][proof]
    check(primary['kernel']['method']=='leanchecker -v','checker')
    for n in (proof,META['audit_module']):
        rec=META['modules'][n]
        check(rec['flags']==['-j1','--trust=0','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false'],n+' flags')
        text=(BASE/rec['source']).read_text(encoding='utf8')
        body=re.sub(r'/-.*?-/',' ',text,flags=re.S)
        body=re.sub(r'--.*','',body)
        check(not re.search(r'\b(?:axiom|admit|sorry|sorryAx|native_decide|unsafe|implemented_by)\b',body),n+' declaration safety')
        deps=[d for d in re.findall(r'^import ([\w.]+)',body,re.M) if d.split('.')[0] not in ('Mathlib','Lean')]
        check(set(deps)==set(rec['local_import_sha256']),n+' imports')
    if proof=='CutMultiplicity':
        path=BASE/'receipts/RawCut-manifest.json'
        check(digest(path)==META['raw_manifest'],'RawCut manifest')
        prev=json.loads(path.read_bytes())
        wanted={n:x for n,x in prev['modules'].items() if n!=prev['audit_module']}
        check(len(wanted)==230 and all(META['modules'][n]==x for n,x in wanted.items()),'RawCut records')
        check(len(META['modules'])==232,'CutMultiplicity source count')
        original=prev['modules'][prev['audit_module']]
        previous=BASE/prev['audit_log']
        check(digest(previous)==original['strict']['log_sha256'] and original['strict']['exit']==0,'prior audit log')
        check(digest(BASE/'receipts/AuditRawCut.lean')==original['source_sha256'],'prior inspection source')
        audit_declarations(previous.read_text(encoding='utf8'),prev['audited'])
        text=(BASE/primary['source']).read_text(encoding='utf8')
        bodies=re.findall(r'(?ms)^section\n(variable .*?\n)end\n',text)
        original_modules=json.loads((BASE/'combinatorics.json').read_bytes())
        check(len(bodies)==len(original_modules)==4,'combinatorial excerpts')
        for body,(source,stamp) in zip(bodies,original_modules.items()):
            file=BASE/'receipts/packing'/Path(source).name
            check(digest(file)==stamp['sha256'] and body in file.read_text(encoding='utf8'),source)
            check(hashlib.sha256(body.encode()).hexdigest()==stamp['body'],source+' exact proof')
    else:
        check(proof=='SourceCapacity' and len(META['modules'])==2,'scope')
    print('Checked the new source, strict options, imports and proof scope.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check-only',action='store_true',help='check packaged hashes and receipts without running Lean')
    p.add_argument('--mathlib',type=Path,help='exact Git checkout with Mathlib and package caches')
    p.add_argument('--lean-bin',type=Path,help='directory with lean and leanchecker executables')
    p.add_argument('--build-dir',type=Path,help='new output directory outside the source package')
    p.add_argument('--library',action='append',type=Path,default=[],help='additional package lib/lean root')
    args=p.parse_args()
    verify_records()
    verify_supplement()
    audit_declarations((BASE/META['audit_log']).read_text(encoding='utf8'),META['audited'])
    if args.check_only:return
    check(args.mathlib and args.build_dir,'select --mathlib and --build-dir')
    ml=args.mathlib.resolve()
    commit=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
    check(commit==META['mathlib_commit'],'Mathlib commit mismatch')
    check((ml/'.lake/build/lib/lean/Mathlib').is_dir(),'Mathlib cache missing')
    leanbin=args.lean_bin.resolve() if args.lean_bin else Path(shutil.which('lean') or '').parent.resolve()
    lean=leanbin/('lean.exe' if os.name=='nt' else 'lean')
    kernel=lean.with_name('leanchecker.exe' if os.name=='nt' else 'leanchecker')
    check(META['lean_commit'] in subprocess.check_output([lean,'--version'],text=True),'Lean commit mismatch')
    check(kernel.is_file(),'leanchecker missing')
    build=args.build_dir.resolve()
    check(not build.is_relative_to(BASE) and not build.exists(),'use a fresh directory outside the source package')
    obj=build/'objects'
    obj.mkdir(parents=True)
    pkgroots=[ml/'.lake/packages']
    if ml.parent.name=='packages':pkgroots.append(ml.parent)
    libs=[ml/'.lake/build/lib/lean',obj,*[p.resolve() for p in args.library]]
    for r in pkgroots:
        if r.is_dir():
            libs.extend(d.resolve() for d in r.glob('*/.lake/build/lib/lean') if d.is_dir())
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,dict.fromkeys(libs))),PATH=str(leanbin)+os.pathsep+os.environ['PATH'])
    stamps={}
    for m,info in META['modules'].items():
        check(all(n in stamps for n in info['local_import_sha256']),m+' import order')
        path=Path(*m.split('.')).with_suffix('.lean')
        out=obj/path.with_suffix('.olean')
        out.parent.mkdir(exist_ok=True,parents=True)
        cmd=[lean,*info['flags'],'-o',out,path]
        text=run(cmd,BASE/'src',env,build/'logs'/(m+'.log'))
        stamps[m]={'source':info['source_sha256'],'object':digest(out)}
        if m==META['audit_module']:audit_declarations(text,META['audited'])
    for root in sorted({s.split('.')[0] for s in stamps}):
        expected={m for m in stamps if m.split('.')[0]==root}
        txt=run([kernel,'-v',root],BASE/'src',env,build/'logs'/(root+'.kernel.log'))
        got=set(re.findall(r'(?m)^replaying (\S+)$',txt))
        check(got==expected,'replay mismatch '+root)
    (build/'replay.json').write_text(json.dumps(stamps,indent=1),encoding='utf8')
    print('All',len(stamps),'direct targets checked.')
if __name__=='__main__':main()
