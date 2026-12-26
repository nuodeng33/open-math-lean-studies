"""Build one seed-1234 Jacobian certificate, or verify its raw logs offline."""
from pathlib import Path
from hashlib import sha256
import argparse, base64, json, lzma, os, re, shutil, subprocess, sys, time, zlib

HERE = Path(__file__).resolve().parent
PIN = 'ea9f3ae9cbaad1e8ca5d3ee14f980a44f8c466bb0b98e8cff8ff1e095d7b69e5'
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
LEGACY = ['-j1', '--trust=0']
STRICT = [*LEGACY, '-DwarningAsError=true', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
CHUNK = 11200
TARGET = 'MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedDense.R{}.printed_det'


def check(ok, why):
    if not ok:
        raise ValueError(str(why))


def digest(raw):
    return sha256(raw).hexdigest()


def packed(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',', ':')) + '\n').encode()


def save(file, raw):
    file.parent.mkdir(parents=True, exist_ok=True)
    tmp = file.with_name(file.name + '.partial')
    tmp.write_bytes(raw)
    tmp.replace(file)


def unique(pairs):
    d = {}
    for k, v in pairs:
        check(k not in d, 'duplicate key ' + k)
        d[k] = v
    return d


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def path(m):
    parts = m.split('.')
    check(all(p.isidentifier() for p in parts), m)
    return Path(*parts).with_suffix('.lean')


def flags(m):
    return LEGACY if m.startswith('MatrixCertificates.') else STRICT


def inventory():
    raw = (HERE / 'plan.json').read_bytes()
    check(digest(raw) == PIN, 'plan')
    plan = parse(raw)
    check(plan['lean'] == LEAN and plan['mathlib'] == plan['dependencies']['mathlib'] == MATHLIB, 'pins')
    check(plan['flags'] == STRICT and plan['legacy'] == LEGACY, 'strict options')
    return plan


def load(name, entry):
    data = (HERE / name).read_bytes()
    check(len(data) == entry['bytes'] and digest(data) == entry['sha256'], name)
    files = parse(lzma.decompress(data, memlimit=64 << 20))
    return {n: text.encode() for n, text in files.items()}


def layout(tag, plan):
    case = plan['cases'][tag]
    full = load('common.json.xz', plan['common'])
    extra = load('R' + tag + '.json.xz', case['row'])
    check(full.keys().isdisjoint(extra), 'row collision')
    full.update(extra)
    probe = full.pop('InspectR' + tag)
    check(digest(probe) == case['audit'], 'inspection source')
    check(set(case['order']) == set(case['sources']) == set(case['imports']), 'source coverage')
    check(len(set(case['order'])) == len(case['order']), 'duplicates')
    check(all(n.startswith('PrintedDense.') for n in case['active']), 'active scope')
    check(case['order'] == case['base'] + case['active'] or
          (set(case['base']).isdisjoint(case['active']) and
           set(case['order']) == set(case['base']) | set(case['active'])), 'scope')
    check(case['order'][-1] == case['target'] == 'PrintedDense.R' + tag + '.Final', 'root')
    modules = {}
    mathlib = set()
    for n in case['order']:
        path(n)
        data = full[n]
        check(digest(data) == case['sources'][n], n + ' source')
        source = re.sub(r'/-.*?-/', ' ', data.decode('utf8'), flags=re.S)
        source = re.sub(r'--.*', '', source)
        deps = re.findall(r'^(?:public )?import (?:all )?([\w.]+)', source, re.M)
        check([d for d in deps if d in modules] == case['imports'][n], n + ' import list')
        for d in deps:
            if d.startswith('Mathlib.'):
                mathlib.add(d)
            else:
                check(d in modules or d.split('.')[0] in ('Lean','Init','Std','Batteries','Aesop','Qq'), d)
        if n in case['active']:
            check(not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b', source), n)
        modules[n] = data
    check(sorted(mathlib) == plan['mathlib_modules'], 'Mathlib inventory')
    root = modules[case['target']].decode('utf8')
    check(f'theorem printed_det : (printedJacobian {tag}).det = (printedJacDet {tag} : ZMod 1009)' in root, 'claim')
    for name in ('rows', 'triangular'):
        check(re.search(r'^theorem ' + name + r' : .* 0 ' + str(case['size']) + r' :=$', root, re.M), name)
    return modules, probe


def valid_log(raw, label):
    text = raw.decode('utf8')
    check(not re.search(r'(?m)(?:^|\s)(?:warning|error)(?:\([^)]*\))?:|\b(?:PANIC|sorryAx|Lean\.ofReduce\w+)\b', text),
          (label, text[-1300:]))
    return text


def audit(tag, case, raw):
    text = valid_log(raw, 'inspection')
    decls = [parse(v) for v in re.findall(r'^DECL (.+)$', text, re.M)]
    modules = re.findall(r'^MODULE (\S+) (\d+)$', text, re.M)
    prints = re.findall(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", text, re.M)
    check(sorted(m for m, _ in modules) == sorted(case['active']), 'inspection coverage')
    counts = {m: [0, 0] for m in case['active']}
    check(0 < len(decls) == len(prints)-1 == sum(int(v) for _, v in modules), 'audit count')
    names = {}
    for d, (n, axs) in zip(decls, prints):
        check(d['name'] == n and set(axs.replace(',', ' ').split()) == set(d['axioms']) <= ALLOWED, n)
        check(type(d['theorem']) == bool and n not in names, n)
        counts[d['module']][0] += 1
        counts[d['module']][1] += int(d['theorem'])
        names[n] = d
    check(all(counts[n][0] == int(k) for n, k in modules), 'module totals')
    target = TARGET.format(tag)
    check(prints[-1][0] == target and names[target]['theorem'] and names[target]['module'] == case['target'], target)
    check(set(prints[-1][1].replace(',', ' ').split()) == set(names[target]['axioms']), 'endpoint')
    return counts


def verify(tag, plan, record, logs):
    case = plan['cases'][tag]
    check(record['case'] == tag and record['plan'] == PIN, 'receipt identity')
    check(record['driver'] == digest(Path(__file__).read_bytes()), 'driver hash')
    check(record['flags'] == STRICT and record['legacy'] == LEGACY, 'options')
    check(record['dependencies'] == plan['dependencies'], 'Git revisions')
    check(LEAN in record['version'] and '4.37.1' in record['version'], 'Lean pin')
    check(record['target'] == TARGET.format(tag), 'target name')
    check(record['inspection'] == case['audit'], 'inspection program')
    check(record['replayed'] == case['active'], 'kernel order')
    check(set(record['objects']) == set(case['order']), 'module list')
    expected = {n+'.strict.log' for n in case['order']} | {n+'.kernel.log' for n in case['active']} | {'Inspect.log'}
    check(set(logs) == set(record['logs']) == expected, 'raw log inventory')
    for name in expected:
        log = logs[name]
        item = record['logs'][name]
        valid_log(log, name)
        check(item['exit'] == 0 and item['sha256'] == digest(log) and item['seconds'] >= 0, name)
    for n in case['order']:
        item = record['objects'][n]
        check(item['source'] == case['sources'][n], n + ' source receipt')
        check(re.fullmatch('[0-9a-f]{64}', item['object']) and re.fullmatch('[0-9a-f]{64}', item['artifacts']), n)
        check(item['imports'] == digest(packed({d:record['objects'][d]['object'] for d in case['imports'][n]})), n + ' dependency digest')
    for n in case['active']:
        check(logs[n+'.kernel.log'].decode('utf8').splitlines() == ['replaying ' + n], n)
    table = audit(tag, case, logs['Inspect.log'])
    check(table == record['modules'], 'declarations')
    return table


def artifacts(obj):
    return {p.name:digest(p.read_bytes()) for p in sorted(obj.parent.glob(obj.stem+'.*')) if p.is_file()}


def execute(args, cwd, env):
    start = time.monotonic()
    p = subprocess.run(list(map(str, args)), cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(p.returncode == 0, (args[-1], p.returncode, p.stdout[-1600:].decode('utf8', 'replace')))
    valid_log(p.stdout, str(args[-1]))
    return p.stdout, {'sha256': digest(p.stdout), 'exit':0, 'seconds':round(time.monotonic()-start, 3)}


def build(tag, plan, sources, probe, out, bindir, packages, resume=False):
    check(sys.platform == 'linux', 'Linux build only')
    case = plan['cases'][tag]
    out.mkdir(parents=True, exist_ok=resume)
    src, obj, dest = out/'src', out/'objects', out/'logs'
    for d in (src, obj, dest):
        d.mkdir(exist_ok=resume)
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_SYSROOT=str(bindir.parent))
    for k in ('LEAN_SRC_PATH','LEAN_PATH'):
        env.pop(k, None)
    libs = [obj]
    for k, rev in plan['dependencies'].items():
        repo = packages / k
        head = execute(['git', 'rev-parse', 'HEAD'], repo, env)[0].decode().strip()
        dirty = execute(['git', 'status', '--porcelain', '-uno'], repo, env)[0]
        check(head == rev and not dirty.strip(), 'repository ' + k)
        root = repo / '.lake/build/lib/lean'
        if root.is_dir():
            libs.append(root)
    mathlib = packages/'mathlib/.lake/build/lib/lean'
    check(all((mathlib/path(m).with_suffix('.olean')).is_file() for m in plan['mathlib_modules']), 'missing Mathlib objects')
    env['LEAN_PATH'] = os.pathsep.join(map(str, libs))
    lean, checker = bindir/'lean', bindir/'leanchecker'
    version = execute([lean,'--version'], src, env)[0].decode().strip()
    check(LEAN in version and '4.37.1' in version and checker.is_file(), 'Lean binaries')
    mark = out/'checkpoint.json'
    report = dict(plan=PIN, case=tag, driver=digest(Path(__file__).read_bytes()), flags=STRICT, legacy=LEGACY,
                  dependencies=plan['dependencies'], version=version, objects={}, logs={}, replayed=[],
                  target=TARGET.format(tag), inspection=case['audit'])
    if resume and mark.is_file():
        saved = parse(mark.read_bytes())
        check(all(saved[k] == v for k, v in report.items() if k not in ('objects','logs','replayed')), 'resume mismatch')
        report = saved
    logs = {}
    for file, info in report['logs'].items():
        check(Path(file).name == file, 'log path')
        logs[file] = (dest/file).read_bytes()
        check(digest(logs[file]) == info['sha256'] and info['exit'] == 0, file)
        valid_log(logs[file], file)
    def store(name, cmd):
        raw, item = execute(cmd, src, env)
        save(dest/name, raw)
        logs[name] = raw
        report['logs'][name] = item
        print(name, item['seconds'], flush=True)
    def save_checkpoint():
        save(mark, packed(report))
    for n, buf in sources.items():
        f = path(n)
        o = obj/f.with_suffix('.olean')
        if n not in report['objects']:
            save(src/f, buf)
            o.parent.mkdir(parents=True, exist_ok=True)
            store(n+'.strict.log', [lean,*flags(n),'-o',o,f])
        check((src/f).read_bytes() == buf and o.is_file(), n)
        row = dict(source=digest(buf), object=digest(o.read_bytes()), artifacts=digest(packed(artifacts(o))),
                   imports=digest(packed({d:report['objects'][d]['object'] for d in case['imports'][n]})))
        check(row == report['objects'].setdefault(n, row), 'object drift ' + n)
        save_checkpoint()
    target = 'InspectR'+tag+'.lean'
    save(src/target, probe)
    if 'Inspect.log' not in report['logs']:
        store('Inspect.log', [lean,*STRICT,target])
    report['modules'] = audit(tag, case, logs['Inspect.log'])
    save_checkpoint()
    for n in case['active']:
        if n not in report['replayed']:
            name = n+'.kernel.log'
            store(name, [checker,'-v',n])
            check(logs[name].decode().splitlines() == ['replaying '+n], n)
            report['replayed'].append(n)
            save_checkpoint()
    for n, data in sources.items():
        f = path(n)
        o = obj/f.with_suffix('.olean')
        check((src/f).read_bytes() == data and digest(o.read_bytes()) == report['objects'][n]['object'] and
              digest(packed(artifacts(o))) == report['objects'][n]['artifacts'], 'post-replay identity ' + n)
    check((src/target).read_bytes() == probe, 'inspection source after replay')
    verify(tag, plan, report, logs)
    payload = packed(dict(receipt=report, logs={k:v.decode('utf8') for k,v in logs.items()}))
    encoded = base64.b64encode(zlib.compress(payload, 9))
    save(out/'verified.json', packed(report))
    save(out/'receipt.b64', encoded)
    print('verified', tag, 'receipt', digest(packed(report)), 'packet', digest(encoded), 'chunks', (len(encoded)+CHUNK-1)//CHUNK, flush=True)


def restore(tag, plan, raw, dest):
    enc = b''.join(raw.split())
    data = zlib.decompressobj()
    body = data.decompress(base64.b64decode(enc, validate=True), 50<<20)
    check(data.eof and not data.unused_data and not data.unconsumed_tail, 'compressed packet')
    payload = parse(body)
    report = payload['receipt']
    logs = {k:v.encode('utf8') for k,v in payload['logs'].items()}
    table = verify(tag, plan, report, logs)
    if dest:
        dest.mkdir(parents=True, exist_ok=False)
        for name, data in logs.items():
            check(Path(name).name == name, 'log path')
            save(dest/'logs'/name, data)
        save(dest/'verified.json', packed(report))
    print('verified', tag, 'receipt', digest(packed(report)), 'packet', digest(enc), 'logs', len(logs),
          'modules', len(table), 'declarations', sum(v[0] for v in table.values()), 'theorems', sum(v[1] for v in table.values()))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--case', default='1')
    cli.add_argument('--bin', type=Path)
    cli.add_argument('--packages', type=Path)
    cli.add_argument('--output', type=Path)
    cli.add_argument('--resume', action='store_true')
    cli.add_argument('--extract', type=Path)
    cli.add_argument('--verify', type=Path)
    cli.add_argument('--save', type=Path)
    cli.add_argument('--mathlib', action='store_true')
    cli.add_argument('--chunk', type=int)
    arg = cli.parse_args()
    if arg.chunk is not None:
        check(arg.output is not None, '--output required')
        enc = (arg.output/'receipt.b64').read_bytes()
        k = arg.chunk
        check(k >= 0 and k * CHUNK < len(enc), 'zero-based chunk outside packet')
        print(enc[k*CHUNK:(k+1)*CHUNK].decode('ascii'))
        return
    plan = inventory()
    if arg.mathlib:
        print('\n'.join(plan['mathlib_modules']))
        return
    tag = arg.case
    check(tag in plan['cases'], 'case')
    sources, inspect = layout(tag, plan)
    if arg.verify:
        return restore(tag, plan, arg.verify.read_bytes(), arg.save)
    if arg.extract:
        arg.extract.mkdir(parents=True, exist_ok=False)
        for n, buf in sources.items():
            save(arg.extract/path(n), buf)
        save(arg.extract/('InspectR'+tag+'.lean'), inspect)
    if arg.output:
        check(arg.bin and arg.packages, '--bin and --packages required')
        return build(tag, plan, sources, inspect, arg.output.resolve(), arg.bin.resolve(), arg.packages.resolve(), arg.resume)
    print('input hashes only', tag, len(sources), 'sources', len(plan['cases'][tag]['active']), 'active', PIN)


if __name__ == '__main__':
    main()
