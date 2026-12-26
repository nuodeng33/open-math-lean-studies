"""Chapter 5 printed finite maps. Source checks and Linux proof replay."""
from pathlib import Path
from hashlib import sha256
import argparse
import base64
import json
import os
import re
import shutil
import subprocess
import sys
import time
import zipfile
import zlib

ROOT = Path(__file__).resolve().parent
PIN = '0675730945211bc41d5a786fa895b28a0d5697cfde0f234b0a67566edc02671a'
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
LEGACY = ['-j1','--trust=0']
FLAGS = [*LEGACY,'-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
ALLOWED = {'propext','Quot.sound','Classical.choice'}
BLOCK = 11200


def require(cond, message):
    if not cond:
        raise ValueError(str(message))


def sha(b):
    return sha256(b).hexdigest()


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',',':'))+'\n').encode()


def unique(kv):
    result = {}
    for k, v in kv:
        require(k not in result, 'duplicate key '+k)
        result[k] = v
    return result


def parse(buf):
    return json.loads(buf, object_pairs_hook=unique)


def save(p, data):
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name+'.part')
    tmp.write_bytes(data)
    tmp.replace(p)


def rel(m):
    require(all(i.isidentifier() for i in m.split('.')), m)
    return Path(*m.split('.')).with_suffix('.lean')


def inputs():
    raw = (ROOT/'plan.json').read_bytes()
    require(sha(raw) == PIN, 'plan digest')
    p = parse(raw)
    require(p['lean'] == LEAN and p['mathlib'] == p['dependencies']['mathlib'] == MATHLIB, 'pins')
    require(p['flags'] == FLAGS and p['legacy'] == LEGACY, 'flags')
    return p


def flags(m):
    return LEGACY if m.startswith('MatrixCertificates.') else FLAGS


class Source:
    def __init__(self, p, tag):
        self.p, self.tag = p, tag
        self.case = p['cases'][tag]
        self.modules = {}
        self.archives = {}
        def visit(n):
            if n in self.modules:
                return
            info = p['sources'][n]
            for d in info['imports']:
                visit(d)
            self.modules[n] = info
        visit(self.case['top'])
        self.active = [n for n in self.modules if n.startswith('PrintedDense.')]
        require(len(self.modules)==self.case['size'] and len(self.active)==self.case['active'], 'closure')
        require(sorted({m for v in self.modules.values() for m in v['mathlib']})==self.case['mathlib'], 'Mathlib list')
        self.probe = self.case['probe'].encode()
        require(sha(self.probe)==self.case['inspection'], 'probe')
        for kind in sorted({v['file'] for v in self.modules.values()}):
            path = ROOT/(kind+'.zip')
            meta = p['files'][kind]
            require(path.stat().st_size == meta['bytes'] and sha(path.read_bytes())==meta['sha256'], path)
            archive = zipfile.ZipFile(path)
            wanted = ['src/'+rel(n).as_posix() for n,v in p['sources'].items() if v['file']==kind]
            require(sorted(archive.namelist())==sorted(wanted), 'archive membership '+kind)
            self.archives[kind] = archive

    def data(self, n):
        info = self.modules[n]
        code = self.archives[info['file']].read('src/'+rel(n).as_posix())
        if 'balanced_end' in info:
            require(sha(code)==info['archived'], n+' archived source')
            old=(' %d :=\n  block_ok (by rw [entries_len];decide) (by rfl)' % info['balanced_end']).encode()
            require(code.count(old)==1, n+' last row')
            code=code.replace(old, old.replace(b';decide', b''))
        require(sha(code)==info['source'], n+' source')
        return code

    def check(self, extract=None):
        if extract:
            extract.mkdir(parents=True, exist_ok=False)
        seen = set()
        for n, info in self.modules.items():
            data = self.data(n)
            src = re.sub(r'/-.*?-/', ' ', data.decode('utf-8-sig'), flags=re.S)
            src = re.sub(r'--.*', '', src)
            require(not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|initialize|builtin_initialize)\b', src), n)
            ds = re.findall(r'^(?:public )?import (?:all )?([\w.]+)', src, re.M)
            local = [d for d in ds if d.split('.')[0] not in ('Lean','Mathlib','Init','Std','Qq','Batteries','Aesop')]
            require(local==info['imports'] and all(d in seen for d in local), n+' imports')
            require(sorted({d for d in ds if d.startswith('Mathlib.')})==info['mathlib'], n+' dependencies')
            seen.add(n)
            if extract:
                save(extract/rel(n),data)
        if extract:
            save(extract/'Inspect.lean',self.probe)
        print('Checked input bytes', self.tag, len(seen), 'active', len(self.active), flush=True)



def clean(raw, name):
    text = raw.decode('utf8')
    require(not re.search(r'(?m)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx|Lean\.ofReduce\w+)\b', text), (name,text[-1000:]))
    return text


def inspect(job, raw):
    txt = clean(raw, 'inspection')
    mods = re.findall(r'^MODULE (\S+) (\d+)$', txt, re.M)
    decls = [parse(v) for v in re.findall(r'^DECL (.+)$', txt, re.M)]
    prints = re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", txt, re.M)
    require(sorted(n for n,_ in mods)==sorted(job.active), 'audit module scope')
    claims = job.case['claims']
    require(len(prints)==len(decls)+len(claims) and len(decls)==sum(int(k) for _,k in mods)>0, 'audit count')
    totals = {m:[0,0] for m in job.active}
    actual = {}
    for d, (n,axs) in zip(decls, prints):
        require(d['name']==n and set(d['axioms'])==set(axs.replace(',',' ').split())<=ALLOWED, n)
        require(type(d['theorem']) is bool, n)
        totals[d['module']][0] += 1
        totals[d['module']][1] += int(d['theorem'])
        if n in claims:
            require(n not in actual and d['theorem'], n)
            actual[n] = set(d['axioms'])
    require(all(totals[n][0]==int(k) for n,k in mods), 'per-module count')
    for expected, (n,axs) in zip(claims,prints[len(decls):]):
        require(expected==n and actual[n]==set(axs.replace(',',' ').split()), n)
    require('WITNESS ' not in txt and len(claims)==12, 'printed claims')
    return totals


def run(cmd, cwd, env):
    t = time.monotonic()
    proc = subprocess.run(list(map(str,cmd)), cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode==0, (cmd[-1], proc.returncode, proc.stdout[-1800:].decode('utf8','replace')))
    clean(proc.stdout, str(cmd[-1]))
    return proc.stdout, dict(sha256=sha(proc.stdout),exit=0,seconds=round(time.monotonic()-t,3))


def artifacts(obj):
    return {f.name:sha(f.read_bytes()) for f in sorted(obj.parent.glob(obj.stem+'.*')) if f.is_file()}


def row(m, desc, entries, obj):
    return dict(source=desc['source'], object=sha(obj.read_bytes()), artifacts=sha(canonical(artifacts(obj))),
                imports=sha(canonical({d:entries[d]['object'] for d in desc['imports']})))


def oldproof(desc, item):
    prior = desc.get('prior')
    if prior and prior[1:]==[item['object'],item['imports']] and (
            prior[0]!='PrintedJ' or desc['prior_artifacts']==item['artifacts']):
        return prior[0]
    return None


def tool_id(plan):
    return dict(driver=sha(Path(__file__).read_bytes()), plan=PIN, flags=FLAGS, legacy=LEGACY, dependencies=plan['dependencies'])


def archives(job, folder):
    folder = folder.resolve()
    old = folder/'PrintedJ'
    for name,check in job.p['prior']['PrintedJ'].items():
        require(sha((old/name).read_bytes())==check, 'PrintedJ '+name)
    subprocess.run([sys.executable,'-B',str(old/'verify_closure.py')],cwd=old,check=True)
    joint = {}
    for tag in ('1','6'):
        buf = b''.join((old/'Receipts'/('R'+tag+'.b64')).read_bytes().split())
        rec = parse(zlib.decompress(base64.b64decode(buf,validate=True)))['receipt']
        require(sha(canonical(rec))==job.p['receipt'][tag],tag)
        for n,x in rec['objects'].items():
            require(joint.setdefault(n,x)==x,n+' earlier identity')
    require(len(joint)==130 and set(joint)<=set(job.modules),'joint closure')
    source = (folder/'PrintedShort/original-determinants/replay.json').read_bytes()
    require(sha(source)==job.p['determinants'],'printed determinant input')
    table = parse(source)
    require(len(table)==len(job.p['table'])==8,'printed row count')
    for i,row in enumerate(job.p['table']):
        require(table[i]['row']==i and row['seed']==1234 and row['p']==1009 and
                all(table[i][k]==v for k,v in row.items()),'printed data')
    by_name = {}
    total = 0
    for n, desc in job.modules.items():
        if 'prior' not in desc:
            continue
        label, obj, parents = desc['prior']
        if label=='PrintedJ':
            require(joint[n]==dict(source=desc['source'],object=obj,imports=parents,
                    artifacts=desc['prior_artifacts']),n+' published proof')
            require(sha(canonical({m:joint[m]['object'] for m in desc['imports']}))==parents,n+' published imports')
            total += 1
            continue
        if label not in by_name:
            home = folder/label
            pinned = job.p['prior'][label]
            manifest = (home/'manifest.json').read_bytes()
            require(sha(manifest)==pinned['manifest'] and sha((home/'SHA256SUMS').read_bytes())==pinned['sums'], label+' archive')
            doc = parse(manifest)
            require(doc['lean_commit']==LEAN and doc['mathlib_commit']==MATHLIB,label+' pins')
            by_name[label] = doc['modules']
        records = by_name[label]
        r = records[n]
        require(r['source_sha256']==desc['source'] and r['object_sha256']==obj,n+' predecessor')
        require(any(k in r for k in ('kernel','reuse','historical')),n+' predecessor status')
        require(sha((folder/label/r['source']).read_bytes())==desc['source'],n+' previous bytes')
        require(set(r['local_import_sha256'])==set(desc['imports']),n+' previous imports')
        require(sha(canonical({d:records[d]['object_sha256'] for d in desc['imports']}))==parents,n+' old objects')
        total += 1
    print('Checked source and object references against', total, 'published records', flush=True)


def verify(job, report, logs, exhaustive):
    require(all(report[k]==v for k,v in tool_id(job.p).items()), 'driver identity')
    require(report['tag']==job.tag and LEAN in report['version'] and '4.37.1' in report['version'], 'job')
    require(report['claims']==job.case['claims'] and report['inspection']==job.case['inspection'], 'claims')
    require(set(report['objects'])==set(report['coverage'])==set(job.modules), 'coverage')
    cache = report['cache']
    require(set(cache)<=set(job.modules) and all(v in job.p['receipt'].values() for v in cache.values()), 'cache metadata')
    for name, stamp in cache.items():
        desc = job.modules[name]
        require(oldproof(desc, report['objects'][name]) == 'PrintedJ', name+' cache provenance')
        if re.match(r'PrintedDense\.R[0-7]\.', name):
            key = name.split('.')[1][1:]
            require(stamp==job.p['receipt'].get(key), name+' cached row')
    expected = {'Inspect.log'}
    for n, desc in job.modules.items():
        item = report['objects'][n]
        require(item['source']==desc['source'] and all(re.fullmatch(r'[0-9a-f]{64}', item[k]) for k in ('object','artifacts')), n)
        require(item['imports']==sha(canonical({d:report['objects'][d]['object'] for d in desc['imports']})), n+' imports')
        expected.add(n+'.strict.log')
        method = report['coverage'][n]
        if method=='leanchecker -v':
            log = n+'.kernel.log'
            expected.add(log)
            require(logs[log].decode().splitlines()==['replaying '+n], n+' transcript')
        else:
            require(not exhaustive and method in job.p['prior'] and method==oldproof(desc,item), n+' reuse')
    require(set(logs)==set(report['logs'])==expected, 'complete transcript')
    for name, raw in logs.items():
        require(Path(name).name==name, name)
        info = report['logs'][name]
        require(info['exit']==0 and info['seconds']>=0 and sha(raw)==info['sha256'], name)
        clean(raw, name)
    table = inspect(job,logs['Inspect.log'])
    require(report['modules']==table, 'declaration counts')
    print('Verified', job.tag, len(job.modules), 'modules,', list(report['coverage'].values()).count('leanchecker -v'),
          'fresh replays,', sum(v[0] for v in table.values()), 'declarations,', sum(v[1] for v in table.values()), 'theorems', flush=True)


def import_cache(job, opts, version):
    if not opts.reuse:
        return None
    previous = opts.reuse.resolve()
    raw = (previous/'verified.json').read_bytes()
    require(sha(raw)==opts.pin and opts.pin in job.p['receipt'].values(), 'previous receipt hash')
    old = parse(raw)
    require(old['case'] in ('1','6') and old['plan']==job.p['previous'], 'previous identity')
    require(old['flags']==FLAGS and old['legacy']==LEGACY and old['dependencies']==job.p['dependencies'], 'previous flags')
    require(old['version']==version, 'previous toolchain')
    return previous,old


def build(job, args):
    require(sys.platform=='linux', 'native job requires Linux')
    out = args.output.resolve()
    dirs = src, objs, logs = out/'src',out/'objects',out/'logs'
    out.mkdir(parents=True,exist_ok=args.resume)
    for d in dirs:
        d.mkdir(exist_ok=args.resume)
    mark = out/'checkpoint.json'
    bindir, packages = args.bin.resolve(), args.packages.resolve()
    lean, checker = bindir/'lean', bindir/'leanchecker'
    require(lean.is_file() and checker.is_file(), 'binaries')
    env = dict(os.environ, LEAN_SYSROOT=str(bindir.parent), LEAN_NUM_THREADS='1')
    for k in ('LEAN_SRC_PATH','LEAN_PATH'):
        env.pop(k,None)
    libs = [objs]
    for name,rev in job.p['dependencies'].items():
        repo = packages/name
        require(run(['git','rev-parse','HEAD'],repo,env)[0].decode().strip()==rev and
                not run(['git','status','--porcelain','-uno'],repo,env)[0].strip(),name)
        lib = repo/'.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(lib)
    missing = [m for m in job.case['mathlib'] if not (packages/'mathlib/.lake/build/lib/lean'/rel(m).with_suffix('.olean')).is_file()]
    require(not missing, ('missing Mathlib objects',missing))
    env['LEAN_PATH'] = os.pathsep.join(map(str,libs))
    version = run([lean,'--version'],src,env)[0].decode().strip()
    require('4.37.1' in version and LEAN in version, 'version')
    base = dict(**tool_id(job.p),version=version)
    state = dict(**base,objects={},logs={},cache={})
    if args.resume and mark.is_file():
        state = parse(mark.read_bytes())
        require(all(state[k]==v for k,v in base.items()), 'checkpoint identity')
    cache = import_cache(job,args,version)
    tables = {}
    def commit():
        save(mark,canonical(state))
    def confirmed(name):
        data = (logs/name).read_bytes()
        info = state['logs'][name]
        require(sha(data)==info['sha256'] and info['exit']==0, name)
        clean(data,name)
        return data
    def invoke(name,cmd):
        data, info = run(cmd,src,env)
        save(logs/name,data)
        state['logs'][name] = info
        print(name, info['seconds'], flush=True)
        return data
    for n,desc in job.modules.items():
        f = rel(n)
        obj = objs/f.with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        name = n+'.strict.log'
        if n not in state['objects']:
            save(src/f,job.data(n))
            if cache and n in cache[1]['objects']:
                prev,old = cache
                before = prev/'objects'/f.with_suffix('.olean')
                require(row(n,desc,tables,before)==old['objects'][n], n+' cache identity')
                require((prev/'src'/f).read_bytes()==job.data(n),n+' cached source')
                for filename in artifacts(before):
                    shutil.copyfile(before.parent/filename,obj.parent/filename)
                shutil.copyfile(prev/'logs'/name,logs/name)
                state['logs'][name] = old['logs'][name]
                state['cache'][n] = args.pin
                require(row(n,desc,tables,obj)==old['objects'][n],n+' copied artifacts')
            else:
                invoke(name,[lean,*flags(n),'-o',obj,f])
        confirmed(name)
        require((src/f).read_bytes()==job.data(n) and obj.is_file(),n)
        entry = row(n,desc,tables,obj)
        require(state['objects'].setdefault(n,entry)==entry,n+' checkpoint')
        tables[n] = entry
        commit()
    audit = 'Inspect'+job.tag+'.log'
    save(src/'Inspect.lean',job.probe)
    if audit not in state['logs']:
        invoke(audit,[lean,*FLAGS,'Inspect.lean'])
    raw = confirmed(audit)
    counts = inspect(job,raw)
    commit()
    coverage = {}
    for n,desc in job.modules.items():
        name = n+'.kernel.log'
        old = oldproof(desc,tables[n])
        if old and not args.full and name not in state['logs']:
            coverage[n] = old
            continue
        if name not in state['logs']:
            invoke(name,[checker,'-v',n])
        require(confirmed(name).decode().splitlines()==['replaying '+n], n+' explicit kernel')
        coverage[n] = 'leanchecker -v'
        commit()
    meta = {'Inspect.log':state['logs'][audit]}
    transcript = {'Inspect.log':raw}
    for n,desc in job.modules.items():
        require(row(n,desc,tables,objs/rel(n).with_suffix('.olean'))==tables[n],n+' final objects')
        require((src/rel(n)).read_bytes()==job.data(n), n+' final source')
        for name in (n+'.strict.log',n+'.kernel.log'):
            if name in state['logs']:
                transcript[name] = confirmed(name)
                meta[name] = state['logs'][name]
    require((src/'Inspect.lean').read_bytes()==job.probe,'final inspection')
    receipt = dict(**base,tag=job.tag,claims=job.case['claims'],objects=tables,logs=meta,coverage=coverage,
                   cache={n:v for n,v in state['cache'].items() if n in tables},
                   modules=counts,inspection=job.case['inspection'])
    verify(job,receipt,transcript,args.full)
    enc = base64.b64encode(zlib.compress(canonical(dict(receipt=receipt,logs={k:v.decode() for k,v in transcript.items()})),9))
    save(out/(job.tag+'.json'),canonical(receipt))
    save(out/(job.tag+'.b64'),enc)
    print('Final',job.tag,'receipt',sha(canonical(receipt)),'packet',sha(enc),'chunks',(len(enc)+BLOCK-1)//BLOCK,flush=True)


def receive(job,args):
    data = b''.join(args.verify.read_bytes().split())
    if args.packet:
        require(sha(data)==args.packet, 'packet hash')
    decoder = zlib.decompressobj()
    raw = decoder.decompress(base64.b64decode(data,validate=True),64<<20)
    require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail, 'zlib packet')
    payload = parse(raw)
    report = payload['receipt']
    if args.receipt:
        require(sha(canonical(report))==args.receipt, 'receipt hash')
    logs = {k:v.encode() for k,v in payload['logs'].items()}
    verify(job,report,logs,args.full)
    if args.save:
        args.save.mkdir(parents=True,exist_ok=False)
        for name,data_raw in logs.items():
            save(args.save/'logs'/name,data_raw)
        save(args.save/'verified.json',canonical(report))
    print('Return',job.tag,'receipt',sha(canonical(report)),'packet',sha(data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case',default='wiring')
    for name in ('output','bin','packages','extract','reuse','verify','save','archives'):
        parser.add_argument('--'+name,type=Path)
    for name in ('pin','packet','receipt'):
        parser.add_argument('--'+name)
    for name in ('mathlib','resume','full'):
        parser.add_argument('--'+name,action='store_true')
    parser.add_argument('--chunk',type=int)
    args = parser.parse_args()
    p = inputs()
    require(args.case in p['cases'],'case')
    if args.chunk is not None:
        pkt = (args.output/(args.case+'.b64')).read_bytes()
        offset = BLOCK*args.chunk
        require(0<=offset<len(pkt),'chunk index')
        print(pkt[offset:offset+BLOCK].decode('ascii'))
        return
    if args.mathlib:
        print('\n'.join(p['cases'][args.case]['mathlib']))
        return
    job = Source(p,args.case)
    job.check(args.extract)
    if args.archives:
        archives(job,args.archives)
    if args.verify:
        receive(job,args)
    elif args.output:
        require(args.bin and args.packages, 'supply --bin and --packages')
        build(job,args)
    else:
        print('Source inventory only. No Lean invocation.')

if __name__=='__main__':
    main()
