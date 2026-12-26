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
                    check(lines==['replaying '+m],m+' distinct replay target')
                    check(digest(BASE/'ExactReplay.lean')==r['driver_sha256'],m+' replay driver')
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
def verify_programs():
    import csv
    def read(p):return json.loads((BASE/p).read_text(encoding='utf8'))
    def allowed(ax):return set(ax)<={'propext','Classical.choice','Quot.sound'}
    doc=read('receipts/input-digests.json')
    v4={}
    reused={}
    if META['scope']=='Segment':
        f=BASE/'receipts/source-object-receipts.tsv'
        v4={r['module']:r for r in csv.DictReader(f.open(encoding='utf8'),delimiter='\t')}
        check(len(v4)==648,'v4 source count')
        k=read('receipts/kernel-receipts.json')
        check(len(k)==62,'v4 explicit replay count')
        for r in k:
            row=v4[r['module']]
            check(r['exit']==0 and r['source_sha256']==row['source_sha256'] and
                  r['olean_sha256']==row['olean_sha256'],r['module'])
        summary=read('receipts/stage-v4-validation.json')
        check(summary['exact_sha_verified_sources']==647 and not summary['forbidden_tokens'],'v4 scope')
        check(len(summary['axiom_prints'])==43 and all(allowed(r['axioms']) for r in summary['axiom_prints']),'v4 axiom reports')
        f=read('receipts/final-receipt.json')
        check(f['fresh']==61 and f['kernel']==61 and f['reuse']==586,'second-term receipts')
        src=read('SOURCE.json')
        check(src['archive_sha256']==doc['input_archive'],'handoff identity')
        check(len(src['modules'])==42,'handoff count')
        deriv=read('derivation/derived.json')
        for e in src['modules']:
            name=e['module']
            rec=META['modules'][name]
            if rec['source_sha256']==e['sha256']:continue
            p=BASE/'derivation/original'/Path(e['path']).name
            key=p.stem.removeprefix('TemplateRow')
            check(key in deriv and deriv[key]['original']==digest(p)==e['sha256'],name)
            for nm,ident in deriv[key]['generated'].items():
                check(digest(BASE/'src/SegmentTransfer'/nm)==ident,nm)
            raw=p.read_text(encoding='utf8')
            lit=raw.split('def spec_row'+key,1)[1].split('private theorem check_header')[0].split('set_option maxRecDepth')[0].rstrip()
            data=(BASE/'src/SegmentTransfer'/('TemplateRow'+key+'Data.lean')).read_text(encoding='utf8')
            check('def spec_row'+key+lit in data,name+' literal data')
        comparisons=read('matrix-fingerprints.json')
        printed=read('original-determinants/replay.json')
        check(len(comparisons)==len(printed)==8,'finite pair count')
        expected_v=[455,118,813,735,609,892,552,569]
        expected_j=[560,659,522,576,884,888,390,366]
        for i,(comparison,original) in enumerate(zip(comparisons,printed)):
            a=comparison['first_edition']
            c=comparison['schedule']
            check(comparison['index']==original['row']==i and comparison['modulus']==1009,'row index and prime')
            check(comparison['N']==original['N'] and comparison['L']==original['L'],'row dimensions')
            check(c['source_seed']==1 and a['seed']==original['seed']==1234,'source stream labels')
            check(a['V']==original['detV']==expected_v[i] and a['J']==original['detJ']==expected_j[i],'printed values')
            check(original['matched_matrices'],'forward and adjoint comparison')
            check(digest(BASE/'derivation/original'/c['input'])==c['input_sha256'],'schedule input identity')
            for mat in ('V','J'):
                key=mat+'_sha256'
                check(c[key]!=a[key]==original[key] and 0<c[mat]<1009,'matrix fingerprints')
        print('Verified handoff inputs, exact template factorizations and both matrix identity lists.')
    for n,rec in META['modules'].items():
        if n==META['audit_module']:continue
        if n in META['audited']:
            check('strict' in rec and 'kernel' in rec and n in rec['kernel']['explicit_targets'],n+' active kernel')
            if META['scope']=='PrefixBase':check(rec['source_sha256']==doc['candidate'][n],n+' candidate')
            continue
        ident=rec['source_sha256']
        hist=rec['reuse']
        if hist.endswith('.tsv'):
            check(v4[n]['source_sha256']==ident,n+' historical second-term proof')
        else:
            if hist not in reused:reused[hist]=read(hist)
            d=reused[hist]
            check(str(d['trust'])=='0' and d['lean']==META['lean_commit'] and d['mathlib']==META['mathlib_commit'],n+' pins')
            check(allowed(d['axioms']),n+' upstream axioms')
            names=d['sha256']|d.get('upstream_sha256',{})
            check(ident in (names.get(n),names.get(n.replace('.','/')+'.lean')),n+' historical identity')
            check(n in d['replayed']+d.get('upstream_replayed',[]),n+' historical replay')
    print('Verified every active and historical program record.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check-only',action='store_true',help='check packaged hashes and receipts without running Lean')
    p.add_argument('--mathlib',type=Path,help='exact Git checkout with Mathlib and package caches')
    p.add_argument('--lean-bin',type=Path,help='directory with lean and leanchecker executables')
    p.add_argument('--build-dir',type=Path,help='new output directory outside the source package')
    p.add_argument('--library',action='append',type=Path,default=[],help='additional package lib/lean root')
    args=p.parse_args()
    verify_records()
    verify_programs()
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
