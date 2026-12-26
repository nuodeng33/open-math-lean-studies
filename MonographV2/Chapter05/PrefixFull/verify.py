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
def verify_imports():
    historical={}
    def load(name):
        if name not in historical:historical[name]=json.loads((BASE/name).read_text(encoding='utf8'))
        return historical[name]
    active=META['audited']
    for n,entry in META['modules'].items():
        sha=entry['source_sha256']
        if n==META['audit_module']:continue
        if 'reuse' in entry:
            doc=load(entry['reuse'])
            if 'replay_from_imports' in doc:
                x=doc['replay_from_imports'][n]
                check(x['sha256']==sha,n+' immutable source')
                check(set(x['environment']['axioms'])<={'propext','Classical.choice','Quot.sound'},n+' upstream axioms')
            else:
                check(doc['mathlib']==META['mathlib_commit'] and doc['lean']==META['lean_commit'] and str(doc['trust'])=='0',n+' pins')
                check(set(doc['axioms'])<={'propext','Classical.choice','Quot.sound'},n+' upstream axioms')
                ids=doc['sha256']|doc.get('upstream_sha256',{})
                check(sha in (ids.get(n),ids.get(n.replace('.','/')+'.lean')),n+' upstream identity')
                check(n in doc['replayed']+doc.get('upstream_replayed',[]),n+' upstream replay')
            continue
        check(n in active and 'strict' in entry,n+' local record')
        if 'prior_replay' in entry:
            r=entry['prior_replay']
            check(r['source']==sha and r['exit']==0,n+' prior source and replay')
            for phase in ('kernel','strict'):
                f=BASE/r[phase]['log']
                check(digest(f)==r[phase]['log_sha256'],n+' prior '+phase)
                if phase=='kernel':check('replaying '+n in f.read_text(encoding='utf8').splitlines(),n+' prior explicit target')
        else:
            check('kernel' in entry and n in entry['kernel']['explicit_targets'],n+' fresh replay')
    print('Verified all frozen and fresh kernel coverage records.')

def verify_columns():
    """Match the two modular charts to the original degree words and every suffix column."""
    if META['scope']!='PrefixFull':return
    import ast,hex_witness
    hex_witness.payload(BASE,(BASE/META['audit_log']).read_text(encoding='utf8'),prime=True)
    records={}
    def read_literal(v):
        if isinstance(v,ast.Constant) and isinstance(v.value,int):return v.value
        if isinstance(v,ast.Name):return records[v.id]
        if isinstance(v,ast.Tuple):return tuple(read_literal(a) for a in v.elts)
        if isinstance(v,ast.Dict):return {read_literal(k):read_literal(a) for k,a in zip(v.keys,v.values)}
        if isinstance(v,ast.BinOp):
            if isinstance(v.op,ast.Add):return read_literal(v.left)+read_literal(v.right)
            if isinstance(v.op,ast.Mult):return read_literal(v.left)*read_literal(v.right)
        raise ValueError('unexpected literal')
    source=BASE/'originals/prefix_columns.py'
    check(digest(source)=='37b2f77604f1a99de87e4dd4134c46749c30d2e4fd9c33b4502e444c684a022e','source program')
    for node in ast.parse(source.read_text(encoding='utf8')).body:
        if isinstance(node,ast.Assign):
            name=node.targets[0].id
            check(name in ('init','sq','layer','witnesses'),'degree data')
            records[name]=read_literal(node.value)
    cases=records['witnesses']
    check(list(cases)==[(6,32,9),(7,44,9),(8,56,5),(9,72,6),(10,88,6),(11,108,6)],'column list')
    for (m,r,h),suffix in cases.items():
        tags={}
        for prime,sub in ((127,''),(257,'PrefixSecondPrime/')):
            mod=BASE/'src'/(sub+f'Witness{m}.lean')
            text=mod.read_text(encoding='utf8')
            code=dict(re.findall(r'^def (\w+) : T := (.*)$',text,re.M))
            check(code.pop('TX')=='.x' and code.pop('TOne')=='1','unit and variable')
            basis={1:'TX'}
            used=[]
            seed=1
            def combination(label,keys,early,readout=False):
                nonlocal seed
                expr=code.pop(label)
                def name(d):
                    return basis[d] if d else 'TOne'
                parts=[]
                for col in list(keys)+([0] if readout else []):
                    if col:
                        seed=48271*seed%2147483647
                        value=seed%prime
                    else:value=0
                    mat=re.search(r'entry \(\((\d+), (none|some \d+)\) : Key (\d+)\) \* '+name(col)+r'\)',expr)
                    check(mat is not None and int(mat[1])==value and int(mat[3])==r,(m,prime,label,col,'coefficient'))
                    tag=mat[2]
                    check(tags.setdefault((label,col),tag)==tag,(m,label,col,'same selected columns'))
                    if tag=='none':check(early,(m,prime,label,'discarded suffix parameter'))
                    else:
                        j=int(tag.split()[1])
                        check((j<h)==early,(m,prime,label,'parameter range'))
                        used.append(j)
                    parts.append(f'(entry (({value}, {tag}) : Key {r}) * {name(col)})')
                check(expr=='('+' + '.join(['(0 : T)']+parts)+')',(m,prime,label,'linear combination'))
            word=records['init']+suffix
            check(len(word)==m,m)
            first={}
            for i,(a,b) in enumerate(word,1):
                for key,head in [('TL',a),('TR',b)]:
                    combination(key+str(i),sorted(d for d in basis if d<head),i<=4)
                check(code.pop('TRaw'+str(i))==f'({basis[a]}+TL{i})*({basis[b]}+TR{i})',(m,prime,i,'gate'))
                z=a+b
                actual=f'TRaw{i}'
                if z in basis:
                    check(first[z]==(a,b),(m,prime,i,'repeated pair'))
                    actual+='-'+basis[z]
                    z=max(a+max(x for x in basis if x<b),b+max(x for x in basis if x<a))
                    check(z not in basis,(m,prime,i,'fresh reduced pivot'))
                else:first[z]=(a,b)
                check(code.pop('TG'+str(i))==actual,(m,prime,i,'stored product'))
                basis[z]='TG'+str(i)
            combination('output',basis,False,True)
            check(max(basis)==r and not code and sorted(used)==list(range(r+1)),(m,prime,'all coordinates'))
    print('Verified both streams for all six programs, all gate formulas and every suffix column.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check-only',action='store_true',help='check packaged hashes and receipts without running Lean')
    p.add_argument('--mathlib',type=Path,help='exact Git checkout with Mathlib and package caches')
    p.add_argument('--lean-bin',type=Path,help='directory with lean and leanchecker executables')
    p.add_argument('--build-dir',type=Path,help='new output directory outside the source package')
    p.add_argument('--library',action='append',type=Path,default=[],help='additional package lib/lean root')
    args=p.parse_args()
    verify_records()
    verify_imports()
    verify_columns()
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
