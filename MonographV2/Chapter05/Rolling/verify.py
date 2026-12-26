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
                check('replaying '+m in f.read_text(encoding='utf8').splitlines(),m+' replay missing')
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

def verify_historical():
    import csv
    rv=BASE/'receipts'/'second-term'
    rr=BASE/'receipts'/'preparation'
    def read(p):return json.loads(p.read_text(encoding='utf8'))
    def check_set(rows):
        for axs in rows:
            check(set(axs)<={'propext','Classical.choice','Quot.sound'},str(axs))
    rows={row['module']:row for row in csv.DictReader((rv/'source-object-receipts.tsv').open(encoding='utf8'),delimiter='\t')}
    check(len(rows)==648,'second-term source count')
    for name,row in rows.items():
        rec=META['modules'][name]
        check(row['source_sha256']==rec['source_sha256'] and row['olean_sha256']==rec['object_sha256'],name)
    summary=read(rv/'stage-v4-validation.json')
    check(summary['exact_sha_verified_sources']==647 and not summary['forbidden_tokens'],'historical scope')
    check_set(row['axioms'] for row in summary['axiom_prints'])
    check(len(summary['axiom_prints'])==43,'historical #print count')
    k=read(rv/'kernel-receipts.json')
    check(len(k)==62,'kernel summaries')
    for e in k:
        row=rows[e['module']]
        check(e['exit']==0 and e['source_sha256']==row['source_sha256'] and e['olean_sha256']==row['olean_sha256'],e['module'])
    f=read(rv/'final-receipt.json')
    check(f['fresh']==61 and f['kernel']==61 and f['reuse']==586,'v4 reuse')
    for part,name in [('kernel','SecondTermExactConsumer.kernel.log'),('compile','SecondTermExactConsumer.log')]:
        check(digest(rv/name)==f['supplement_'+part+'_log_sha256'],name)
    pri=read(rr/'independent'/'closure-receipts.json')
    delta=read(rr/'restricted-independent'/'delta-receipts.json')
    check(len(pri['upstream_source_object'])==626,'original dependency count')
    for n,e in pri['upstream_source_object'].items():check(e==rows[n],n)
    check_set(entry[1] for entry in pri['axiom_reports']+delta['axioms'])
    n_extra=0
    for sub in ['independent','restricted-independent']:
        for line in (rr/(sub+'-manifest.txt')).read_text(encoding='utf8').splitlines():
            sig,fname=line.split(maxsplit=1)
            check(digest(rr/fname)==sig,fname)
        for line in (rr/sub/'object-source.sha256').read_text(encoding='utf8').splitlines():
            sig,fname=line.split(maxsplit=1)
            if not fname.endswith('.lean'):continue
            name=Path(fname).stem
            mod=META['modules'][name]
            check(sig==mod['source_sha256'],name)
            check(set(['strict','kernel']) <= set(mod),name)
            n_extra+=1
    check(n_extra==23 and len(META['modules'])==671,'global count')
    print('Verified 648 historical second-term sources and 23 preparation supplements.')
    print('Confirmed 626 shared upstream identities and all recorded axiom reports.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check-only',action='store_true',help='check packaged hashes and receipts without running Lean')
    p.add_argument('--mathlib',type=Path,help='exact Git checkout with Mathlib and package caches')
    p.add_argument('--lean-bin',type=Path,help='directory with lean and leanchecker executables')
    p.add_argument('--build-dir',type=Path,help='new output directory outside the source package')
    p.add_argument('--library',action='append',type=Path,default=[],help='additional package lib/lean root')
    args=p.parse_args()
    verify_records()
    verify_historical()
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

    for root in sorted({s.split('.')[0] for s in stamps}):
        expected={m for m in stamps if m.split('.')[0]==root}
        txt=run([kernel,'-v',root],BASE/'src',env,build/'logs'/(root+'.kernel.log'))
        got=set(re.findall(r'(?m)^replaying (\S+)$',txt))
        check(got==expected,'replay mismatch '+root)
    (build/'replay.json').write_text(json.dumps(stamps,indent=1),encoding='utf8')
    print('All',len(stamps),'direct targets checked.')
if __name__=='__main__':main()
