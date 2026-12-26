"""An independent 22-module Lean extension of a verified limits build."""
from pathlib import Path
from hashlib import sha256
import argparse, base64, json, os, re, subprocess, sys, time, zipfile, zlib

ROOT = Path(__file__).resolve().parent
PIN = '85e3df16f98fefdd6440af9b358aaa2f373a5bd85ddad3cd19d1ff1b6f597fe2'
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
STRICT = ['-j1','--trust=0','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
ALLOWED = {'propext','Classical.choice','Quot.sound'}
WIDTH = 11200


def check(ok, name):
    if not ok:
        raise ValueError(str(name))


def sha(raw):
    return sha256(raw).hexdigest()


def encoded(obj):
    return (json.dumps(obj,ensure_ascii=False,sort_keys=True,separators=(',',':'))+'\n').encode()


def unique(pairs):
    d = {}
    for k,v in pairs:
        check(k not in d, 'duplicate key '+k)
        d[k] = v
    return d


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def save(f, blob):
    f.parent.mkdir(exist_ok=True, parents=True)
    tmp = f.with_name(f.name+'.part')
    tmp.write_bytes(blob)
    tmp.replace(f)


def rel(m):
    check(all(s.isidentifier() for s in m.split('.')), m)
    return Path(*m.split('.')).with_suffix('.lean')


def inputs():
    data = (ROOT/'plan.json').read_bytes()
    check(sha(data)==PIN, 'plan identity')
    p = parse(data)
    check(p['lean']==LEAN and p['mathlib']==p['dependencies']['mathlib']==MATHLIB and p['flags']==STRICT,'toolchain')
    check(len(p['base'])==len(p['base_order'])==626 and set(p['base'])==set(p['base_order']),'base count')
    check(len(p['extensions'])==len(p['order'])==22 and set(p['extensions'])==set(p['order']),'delta count')
    check(len(p['oldnames'])==19 and p['order']==p['oldnames']+['SourceCapacity','AvailableQuotas','QuotaRolling'],'module order')
    check(sha(p['probe'].encode())==p['inspection'],'inspection source')
    seen = set()
    for n in p['base_order']+p['order']:
        row = p['base'].get(n) or p['extensions'][n]
        check(n not in seen and set(row['imports'])<=seen,n+' topological order')
        seen.add(n)
    return p


def layout(p):
    arch = ROOT/'rolling.zip'
    check(sha(arch.read_bytes())==p['payload'],'source archive')
    with zipfile.ZipFile(arch) as z:
        expect = [rel(n).as_posix() for n in p['oldnames']+['SourceCapacity']]
        check(sorted(expect)==sorted(z.namelist()),'archive files')
        files = {n:z.read(rel(n).as_posix()) for n in p['oldnames']+['SourceCapacity']}
    for n in ('AvailableQuotas','QuotaRolling'):
        files[n] = (ROOT/rel(n)).read_bytes()
    mathlib = set()
    for n, raw in files.items():
        entry = p['extensions'][n]
        check(sha(raw)==entry['source'],n+' source')
        code = re.sub(r'/-.*?-/', ' ',raw.decode('utf-8-sig'),flags=re.S)
        code = re.sub(r'--.*','',code)
        check(not re.search(r'\b(?:axiom|admit|sorry|sorryAx|native_decide|unsafe|implemented_by)\b',code),n+' unsafe source')
        parents = re.findall(r'^(?:public )?import (?:all )?([\w.]+)',code,re.M)
        local = [k for k in parents if k.split('.')[0] not in ('Mathlib','Lean','Std','Init','Qq','Aesop','Batteries')]
        check(local==entry['imports'],n+' import list')
        mathlib.update(k for k in parents if k.startswith('Mathlib.'))
    check(sorted(mathlib)==p['mathlib_modules'],'Mathlib dependencies')
    return files


def references(p,folder):
    home = folder/'Rolling'
    raw = (home/'manifest.json').read_bytes()
    check(sha(raw)==p['archive'] and sha((home/'SHA256SUMS').read_bytes())==p['sums'],'Rolling pins')
    records = parse(raw)['modules']
    for n in p['base_order']+p['oldnames']:
        item = p['base'].get(n) or p['extensions'][n]
        old = records[n]
        check(old['source_sha256']==item['source']==sha((home/old['source']).read_bytes()),n+' original source')
        check(set(old['local_import_sha256'])==set(item['imports']),n+' original edges')
    check(sha((folder/'SourceCapacity/src/SourceCapacity.lean').read_bytes())==p['extensions']['SourceCapacity']['source'],'selection proof')
    print('Matched 645 Rolling modules and the SourceCapacity module.')


def clean(raw, ref):
    s = raw.decode('utf8')
    check(not re.search(r'(?m)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx|Lean\.ofReduce\w+)\b',s),(ref,s[-1300:]))
    return s


def import_hash(entry, records):
    return sha(encoded({d:records[d]['object'] for d in entry['imports']}))


def artifact_hash(obj):
    return sha(encoded({f.name:sha(f.read_bytes()) for f in sorted(obj.parent.glob(obj.stem+'.*')) if f.is_file()}))


def limits(p, origin, pin, disk=False):
    raw = (origin/'limits.json' if disk else origin).read_bytes()
    check(sha(raw)==pin,'trusted limits receipt')
    report = parse(raw)
    check(report['tag']=='limits' and report['driver']==p['base_driver'] and report['plan']==p['base_plan'],'parent identity')
    check(report['dependencies']==p['dependencies'] and report['flags']==STRICT and report['legacy']==p['legacy'],'parent settings')
    check(LEAN in report['version'] and '4.37.1' in report['version'],'parent Lean')
    check(len(report['objects'])==756 and set(report['objects'])==set(report['coverage']),'parent closure')
    check('MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.exact_evaluation_limits' in report['claims'],'parent endpoint')
    check(not set(report['objects']).intersection(p['extensions']),'delta collision')
    imported = {}
    for n in p['base_order']:
        item = report['objects'][n]
        entry = p['base'][n]
        check(item['source']==entry['source'] and item['imports']==import_hash(entry,imported),n+' parent linkage')
        check(all(re.fullmatch('[0-9a-f]{64}',item[k]) for k in ('object','artifacts')),n+' parent digests')
        proof = report['coverage'][n]
        names = [n+'.strict.log']
        if proof=='leanchecker -v':
            names.append(n+'.kernel.log')
        else:
            check(proof in ('JointRank','PrintedShort','Rolling') and entry['prior']==[proof,item['object'],item['imports']],n+' parent reuse')
        for key in names:
            record = report['logs'][key]
            check(record['exit']==0 and re.fullmatch('[0-9a-f]{64}',record['sha256']),n+' parent status')
            if disk:
                log = (origin/'logs'/key).read_bytes()
                check(sha(log)==record['sha256'],key)
                clean(log,key)
                if key.endswith('.kernel.log'):
                    check(log.decode().splitlines()==['replaying '+n],n+' parent replay')
        if disk:
            f = rel(n)
            obj = origin/'objects'/f.with_suffix('.olean')
            check(sha((origin/'src'/f).read_bytes())==entry['source'],n+' disk source')
            check(sha(obj.read_bytes())==item['object'] and artifact_hash(obj)==item['artifacts'],n+' disk artifacts')
        imported[n] = item
    if disk:
        for n in p['order']:
            check(not (origin/'objects'/rel(n).with_suffix('.olean')).exists(),n+' shadow object')
    return imported,report['version']


def identity(p,pin,imports,version):
    return dict(driver=sha(Path(__file__).read_bytes()),plan=PIN,parent=pin,base_objects=sha(encoded(imports)),
                version=version,flags=STRICT,dependencies=p['dependencies'],inspection=p['inspection'],claims=p['claims'])


def inspect(p, raw):
    text = clean(raw,'Inspect')
    headers = re.findall(r'^MODULE (\S+) (\d+)$',text,re.M)
    rows = [parse(x) for x in re.findall(r'^DECL (.+)$',text,re.M)]
    prints = re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",text,re.M)
    check(sorted(n for n,_ in headers)==sorted(p['order']),'declaration scope')
    check(0<len(rows)==sum(int(k) for _,k in headers)==len(prints)-len(p['claims']),'declaration count')
    tally = {n:[0,0] for n in p['order']}
    actual = {}
    for row,(name,ax) in zip(rows,prints):
        check(row['name']==name and set(row['axioms'])==set(ax.replace(',',' ').split())<=ALLOWED,name)
        check(type(row['theorem']) is bool,name)
        tally[row['module']][0] += 1
        tally[row['module']][1] += int(row['theorem'])
        if name in p['claims']:
            check(name not in actual and row['theorem'],name+' claim')
            actual[name] = set(row['axioms'])
    check(all(tally[n][0]==int(k) for n,k in headers),'module totals')
    for target,(name,ax) in zip(p['claims'],prints[len(rows):]):
        check(target==name and actual[name]==set(ax.replace(',',' ').split()),name+' endpoint')
    return tally


def verify(p, records, logs, base, ident):
    check(all(records[k]==v for k,v in ident.items()),'receipt identity')
    check(set(records['objects'])==set(p['order']) and records['replayed']==p['order'],'explicit coverage')
    expected = {'Inspect.log'} | {n+suffix for n in p['order'] for suffix in ('.strict.log','.kernel.log')}
    check(set(records['logs'])==set(logs)==expected,'log inventory')
    for name,data in logs.items():
        info = records['logs'][name]
        check(Path(name).name==name and info['exit']==0 and info['seconds']>=0 and info['sha256']==sha(data),name)
        clean(data,name)
    known = dict(base)
    for n in p['order']:
        item = records['objects'][n]
        source = p['extensions'][n]
        check(item['source']==source['source'] and item['imports']==import_hash(source,known),n+' linkage')
        check(all(re.fullmatch('[0-9a-f]{64}',item[k]) for k in ('object','artifacts')),n+' digests')
        check(logs[n+'.kernel.log'].decode().splitlines()==['replaying '+n],n+' replay')
        known[n] = item
    tally = inspect(p,logs['Inspect.log'])
    check(records['modules']==tally,'inspection')
    print('Verified parent linkage for',len(base),'modules,',len(p['order']),'new direct kernel checks,',
          sum(v[0] for v in tally.values()),'declarations,',sum(v[1] for v in tally.values()),'theorems',flush=True)


def execute(cmd, cwd, env):
    start = time.monotonic()
    sub = subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    check(sub.returncode==0,(cmd[-1],sub.returncode,sub.stdout[-2400:].decode('utf8','replace')))
    clean(sub.stdout,str(cmd[-1]))
    return sub.stdout,dict(sha256=sha(sub.stdout),exit=0,seconds=round(time.monotonic()-start,3))


def build(p, files, args):
    check(sys.platform=='linux','Linux build only')
    check(args.output and args.bin and args.packages and args.limits_dir and args.pin,'build arguments')
    origin = args.limits_dir.resolve()
    out = args.output.resolve()
    check(not out.is_relative_to(origin) and not origin.is_relative_to(out),'separate base and output')
    base,version = limits(p,origin,args.pin,True)
    spec = identity(p,args.pin,base,version)
    binpath,packages = args.bin.resolve(),args.packages.resolve()
    lean,checker = binpath/'lean',binpath/'leanchecker'
    check(lean.is_file() and checker.is_file(),'binaries')
    env = dict(os.environ,LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(binpath.parent),GIT_OPTIONAL_LOCKS='0')
    for key in ('LEAN_PATH','LEAN_SRC_PATH'):
        env.pop(key,None)
    out.mkdir(exist_ok=args.resume,parents=True)
    src,objs,dest = out/'src',out/'objects',out/'logs'
    for folder in (src,objs,dest):
        folder.mkdir(exist_ok=args.resume)
    sp = [objs,origin/'objects']
    for k,v in p['dependencies'].items():
        repo = packages/k
        check(execute(['git','rev-parse','HEAD'],repo,env)[0].decode().strip()==v and
              not execute(['git','status','--porcelain','-uno'],repo,env)[0].strip(),k+' checkout')
        lib = repo/'.lake/build/lib/lean'
        if lib.is_dir():
            sp.append(lib)
    check(execute([lean,'--version'],src,env)[0].decode().strip()==version,'Lean version')
    check(all((packages/'mathlib/.lake/build/lib/lean'/rel(m).with_suffix('.olean')).is_file() for m in p['mathlib_modules']),'Mathlib cache')
    env['LEAN_PATH']=os.pathsep.join(map(str,sp))
    mark = out/'checkpoint.json'
    rec = dict(**spec,objects={},logs={},replayed=[])
    if args.resume and mark.is_file():
        rec = parse(mark.read_bytes())
        check(all(rec[k]==v for k,v in spec.items()),'resume identity')
    raw = {}
    def commit():
        save(mark,encoded(rec))
    def invoke(name,argv):
        if name not in rec['logs']:
            data,info = execute(argv,src,env)
            save(dest/name,data)
            rec['logs'][name]=info
            print(name,info['seconds'],flush=True)
        raw[name]=(dest/name).read_bytes()
        info=rec['logs'][name]
        check(info['exit']==0 and info['sha256']==sha(raw[name]),name+' log')
        clean(raw[name],name)
    known=dict(base)
    for n in p['order']:
        f=rel(n)
        o=objs/f.with_suffix('.olean')
        o.parent.mkdir(exist_ok=True,parents=True)
        if n not in rec['objects']:
            save(src/f,files[n])
        invoke(n+'.strict.log',[lean,*STRICT,'-o',o,f])
        check((src/f).read_bytes()==files[n],n+' source')
        item=dict(source=sha(files[n]),object=sha(o.read_bytes()),artifacts=artifact_hash(o),
                  imports=import_hash(p['extensions'][n],known))
        check(rec['objects'].setdefault(n,item)==item,n+' artifact drift')
        known[n]=item
        commit()
    source=p['probe'].encode()
    save(src/'Inspect.lean',source)
    invoke('Inspect.log',[lean,*STRICT,'Inspect.lean'])
    rec['modules']=inspect(p,raw['Inspect.log'])
    commit()
    for n in p['order']:
        invoke(n+'.kernel.log',[checker,'-v',n])
        check(raw[n+'.kernel.log'].decode().splitlines()==['replaying '+n],n+' missing replay')
        if n not in rec['replayed']:
            rec['replayed'].append(n)
        commit()
    check(limits(p,origin,args.pin,True)==(base,version),'parent changed')
    for n in p['order']:
        f=rel(n)
        o=objs/f.with_suffix('.olean')
        check((src/f).read_bytes()==files[n] and sha(o.read_bytes())==known[n]['object'] and
              artifact_hash(o)==known[n]['artifacts'],n+' changed during replay')
    check((src/'Inspect.lean').read_bytes()==source,'changed audit')
    verify(p,rec,raw,base,spec)
    data=base64.b64encode(zlib.compress(encoded(dict(receipt=rec,logs={k:v.decode() for k,v in raw.items()})),9))
    save(out/'verified.json',encoded(rec))
    save(out/'quota.b64',data)
    print('Final quota receipt',sha(encoded(rec)),'packet',sha(data),'chunks',(len(data)+WIDTH-1)//WIDTH,flush=True)


def receive(p,args):
    check(args.limits_json and args.pin and args.receipt and args.packet,'supply parent receipt and both output hashes')
    base,version=limits(p,args.limits_json,args.pin)
    data=b''.join(args.verify.read_bytes().split())
    check(sha(data)==args.packet,'packet digest')
    decoder=zlib.decompressobj()
    payload=decoder.decompress(base64.b64decode(data,validate=True),48<<20)
    check(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,'compressed payload')
    doc=parse(payload)
    check(set(doc)=={'receipt','logs'},'payload keys')
    rec=doc['receipt']
    check(sha(encoded(rec))==args.receipt,'receipt digest')
    raw={k:v.encode('utf8') for k,v in doc['logs'].items()}
    verify(p,rec,raw,base,identity(p,args.pin,base,version))
    if args.save:
        args.save.mkdir(parents=True,exist_ok=False)
        for key,blob in raw.items():
            save(args.save/'logs'/key,blob)
        save(args.save/'verified.json',encoded(rec))
    print('Verified quota receipt',args.receipt,'packet',args.packet)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for opt in ('limits-dir','limits-json','bin','packages','output','archives','verify','save','extract'):
        cli.add_argument('--'+opt,type=Path)
    for opt in ('pin','packet','receipt'):
        cli.add_argument('--'+opt)
    for opt in ('mathlib','resume'):
        cli.add_argument('--'+opt,action='store_true')
    cli.add_argument('--chunk',type=int)
    args=cli.parse_args()
    p=inputs()
    if args.chunk is not None:
        blob=(args.output/'quota.b64').read_bytes()
        i=args.chunk*WIDTH
        check(0<=i<len(blob),'zero-based chunk')
        print(blob[i:i+WIDTH].decode('ascii'))
        return
    if args.mathlib:
        print('\n'.join(p['mathlib_modules']))
        return
    files=layout(p)
    if args.archives:
        references(p,args.archives)
    if args.extract:
        args.extract.mkdir(parents=True,exist_ok=False)
        for n,raw in files.items():
            save(args.extract/rel(n),raw)
        save(args.extract/'Inspect.lean',p['probe'].encode())
    if args.verify:
        receive(p,args)
    elif args.output:
        build(p,files,args)
    else:
        if args.limits_json:
            limits(p,args.limits_json,args.pin)
        print('Verified input inventory only. No Lean invocation.')


if __name__=='__main__':
    main()
