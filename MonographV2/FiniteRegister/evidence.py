"""Read public records. These checks do not invoke Lean."""
import base64
import hashlib
import importlib.util
import json
import re
import zlib
from functools import lru_cache

LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
FLAGS = {'--trust=0', '-DwarningAsError=true', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false'}
AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}


def need(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(v, name, script='replay.py'):
    spec = importlib.util.spec_from_file_location('register_' + name, v/name/script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read(path):
    return json.loads(path.read_bytes())


def source(folder, mod):
    return folder + '/Lean/' + mod.replace('.', '/') + '.lean'


def line_of(text, name):
    label = re.escape(name.split('.')[-1])
    found = [i for i, line in enumerate(text.splitlines(), 1) if re.match(r'^theorem ' + label + r'\b', line)]
    need(len(found) == 1, name)
    return found[0]


def public_log(v, manifest, category, module, key):
    items = [(k, d) for k, d in manifest[category].items() if module in d[key]]
    need(len(items) == 1 and items[0][1]['exit'] == 0, (category, module))
    k, entry = items[0]
    path = ('Kernels/' if category == 'checks' else 'Audits/') + k + '.txt'
    return entry, str(v) + '/' + path


class Local:
    """Connect an exact declaration to its source, audit and kernel record."""
    def __init__(self, v, folder, finite):
        self.v, self.folder, self.finite = v, folder, finite
        self.root = folder + '/Evidence'
        self.m = read(v/self.root/'manifest.json')
        need(self.m['lean'] == LEAN and FLAGS <= set(self.m['flags']), folder)

    @lru_cache(None)
    def text(self, mod):
        data = (self.v/source(self.folder, mod)).read_bytes()
        item = self.m['modules'][mod]
        need(item['exit'] == 0 and item['source'] == sha(data) and
             sha(item['stdout'].encode()) == item['elaboration'], mod)
        self.finite.clean(item['stdout'], mod)
        compiled = data.replace(b'\n', b'\r\n') if item.get('all_crlf') else (
            data[:-1] + b'\r\n' if item['final_crlf'] else data)
        need(sha(compiled) == item['compiled_source'], mod)
        return data.decode()

    @lru_cache(None)
    def audit(self, path, log):
        b = (self.v/path).read_bytes()
        need(sha(b) == log, path)
        k = path.split('/')[-1][:-4]
        text = b.decode()
        self.finite.validate_audit(text, self.m['audits'][k]['counts'])
        return {d['name']: d['module'] for d in
                (json.loads(x[5:]) for x in text.splitlines() if x.startswith('DECL ')) if d['theorem']}

    @lru_cache(None)
    def record(self, mod):
        self.text(mod)
        check, path = public_log(self.root, self.m, 'checks', mod, 'objects')
        audit, apath = public_log(self.root, self.m, 'audits', mod, 'counts')
        self.audit(apath, audit['log'])
        item = self.m['modules'][mod]
        data = (self.v/path).read_bytes()
        need(sha(data) == check['log'] and check['objects'][mod] == item['object'], path)
        self.finite.validate_kernel(data.decode(), check['objects'])
        return dict(module=mod, source=source(self.folder, mod), sha256=item['source'],
                    object=item['object'], kernel=path, kernel_sha256=check['log'],
                    audit=apath, audit_sha256=audit['log'])

    def endpoint(self, mod, name):
        r = self.record(mod)
        need(self.audit(r['audit'], r['audit_sha256']).get(name) == mod, name)
        return dict(**r, theorem=name, line=line_of(self.text(mod), name))


def packet(raw, digest, names):
    need(sha(raw.strip()) == digest, 'receipt SHA256')
    b = json.loads(zlib.decompress(base64.b64decode(raw.strip(), validate=True)))
    ident = b.get('identity', b)
    need(FLAGS <= set(ident['flags']), 'strict flags')
    if 'parent_identity' in ident:
        toolchain = ident['parent_identity']['lean']
    else:
        toolchain = ident.get('lean', ident.get('version'))
    need('version 4.37.1,' in toolchain and LEAN in toolchain, 'toolchain')
    if 'exit' in b:
        logs, codes, hashes = b['logs'], b['exit'], b.get('hashes', b.get('sha256'))
    else:
        logs, codes, hashes = [{k: d[a] for k, d in b['logs'].items()} for a in ('text', 'exit', 'sha256')]
    need(logs.keys() == hashes.keys() == codes.keys(), 'log inventory')
    strict, replayed, inspected = [], [], []
    for k, text in logs.items():
        need(codes[k] == 0 and sha(text.encode()) == hashes[k], k)
        need(not re.search(r'(?im)(?:^|\s)(?:error|warning)(?:\([^)]*\))?:|'
                           r'\b(?:sorryAx|PANIC|Lean\.ofReduce\w+)\b', text), k)
        if k.startswith(('Inspect', 'Audit')):
            inspected.extend(re.findall(r'(?m)^(?:AUDIT|MODULE) (\S+)', text))
        elif '.strict' in k:
            strict.append(k.split('.strict')[0])
        else:
            if k == 'Stock':
                need(text.splitlines() == ['replaying NW019T.Final', 'replaying NW019T.Prepare'], k)
            else:
                need('kernel' in k.lower() and text.strip(), k)
            for line in text.splitlines():
                need(line.startswith('replaying '), k)
                replayed.append(line.removeprefix('replaying '))
    need(sorted(strict) == sorted(inspected) == sorted(replayed) == sorted(b['objects']), 'module inventory')
    for obj in b['objects'].values():
        need(all(v == obj[k[:-6]] for k, v in obj.items() if k.endswith('_after')), 'object changed')
    audit = '\n'.join(t for key, t in logs.items() if key.startswith(('Inspect', 'Audit')))
    for name in names:
        lines = re.findall(r"(?m)^'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", audit)
        expected = 2 if 'parent_identity' in ident else 1
        need(len(lines) == expected and len(set(lines)) == 1 and
             {a.strip() for a in lines[0].split(',')} <= AXIOMS, name)
    return b


def remote(v, folder, mod, b, names, receipt, digest):
    path = source(folder, mod)
    obj = b['objects'][mod]
    data = (v/path).read_bytes()
    need(sha(data) == obj.get('source', obj.get('src')), path)
    return [dict(module=mod, source=path, sha256=sha(data), theorem=name, line=line_of(data.decode(), name),
                 receipt=receipt, receipt_sha256=digest) for name in names]
