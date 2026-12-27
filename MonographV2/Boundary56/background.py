"""Reconstruct only the strict parent closure needed by AllAxes56.

Python 3.11+, standard library. Use parents(repo, full=True) to obtain an
ordered dict mapping every project module to its checked Lean source bytes.
No output files are written unless --out is supplied.
"""
from pathlib import Path
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json

ROOTS = ('Ch6Upper.CubicLineCharts','Ch6Upper.Plane56AxisRatio',
         'Ch6Upper.Plane56AxisBoundary','Ch6Upper.Plane56Exact')
HIST = '608d2d385d8d11b908d04f552a079fdc719e402b0e94dd45bb8dd947616e8113'
QUARTIC = '1ee5322c98330236e4b1f20319fd753600610e2cffcacaa81c6929aab63e148d'


def check(val,what):
    if not val:
        raise ValueError(what)


def manifest(path,key):
    data = path.read_bytes().replace(b'\r\n',b'\n')
    check(sha256(data).hexdigest()==key,path)
    return json.loads(data)


def parents(repo, full=True):
    v = Path(repo).resolve() / 'MonographV2'
    ch = v / 'Chapter06'
    spec = spec_from_file_location("axes56_history",ch / 'histories.py')
    h = module_from_spec(spec)
    spec.loader.exec_module(h)
    base = h.audit
    pack = manifest(ch / 'Quartic56/manifest.json',QUARTIC)
    history = manifest(ch / 'History/manifest.json',HIST)
    visited,entered,parts = {},set(),{}

    def historical(name):
        if not parts:
            # Six merged modules, and exactly their own ingredients.
            blocks = history["blocks"]
            chosen = set()
            def mark(m):
                if m in chosen or not m.startswith("Hist56."):
                    return
                chosen.add(m)
                for parent in blocks[m]["direct"]:
                    mark(parent)
            mark("Hist56.WordExclusions")
            check(len(chosen)==6,"historical closure")
            sub = dict(blocks={n:blocks[n] for n in chosen},
                       order=[n for n in history["order"] if n in chosen])
            originals = {}
            for n in sub["order"]:
                for mod in blocks[n]["ingredients"]:
                    buf = h.raw(h.source(mod))
                    check(base.sha(buf)==history["sources"][mod],mod)
                    originals[mod] = buf
            parts.update(h.assemble(sub,originals))
        return parts[name]

    def data(name):
        if name.startswith('Hist56.'):
            return historical(name)
        rel = base.file_for(name)
        paths = [base.source_for(name), v/'Chapter04/Lean'/rel,
                 v/'Chapter05/PrefixBase/src'/rel, v/'Lean'/rel]
        paths.extend(ch / k / 'src' / rel for k in ('Quartic56','Eight','Open32','History'))
        for p in paths:
            if p.is_file():
                b = base.contents(p)
                if base.sha(b)==pack["sources"][name]:
                    return b
        raise ValueError("Missing or changed source: "+name)

    def visit(n):
        if n in visited:
            return
        check(n not in entered,n+" cycle")
        entered.add(n)
        buf = data(n)
        check(base.sha(buf)==pack["sources"][n],n)
        for name in h.imports(buf):
            if name.split('.')[0] not in h.ed.EXTERNAL:
                visit(name)
        visited[n] = buf
    for n in (ROOTS if full else ROOTS[:1]):
        visit(n)
    check(len(visited)==(451 if full else 74),"module count")
    return visited


if __name__=="__main__":
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--out",type=Path)
    ap.add_argument("--core",action="store_true")
    args=ap.parse_args()
    sources=parents(args.repo,full=not args.core)
    if args.out is not None:
        args.out.mkdir(parents=True,exist_ok=False)
        for n,b in sources.items():
            p=args.out/Path(*n.split('.')).with_suffix('.lean')
            p.parent.mkdir(parents=True,exist_ok=True)
            p.open('xb').write(b)
            check(p.read_bytes()==b,n+" readback")
        (args.out/'order.json').open('x',encoding="utf-8").write(
            json.dumps({n:sha256(b).hexdigest() for n,b in sources.items()},indent=2)+'\n')
    print(len(sources), "parent modules",sum(map(len,sources.values())), "bytes")
