"""Recover the historical generators, statements and hash records for 36 systems."""
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import argparse
import importlib.util
import io
import json
import re

HERE = Path(__file__).resolve().parent
ZIP = "2948b79f4ef8692a574f3835ad21b0a056c80921eff221d57cb346494a4e60c9"
DECODER = "47d502df920d99903de3c9ed4eeefb5675ae72f9dd9de7a0408a833f457b518d"
SUPPORT = {
    "TransferSoundness":"3be62d7a5711fd730e06bd26484cd73392321cbd5accc72f91965808cad4f8f7",
    "TransferChunk":"a160fe2384371d05f6da0038373811d0c8be991a60cfb073ec6aba9298305e93",
    "TransferChunkSoundness":"ebc5020c6cd40c7656c904933821d2bbfe1521424fb1444ee66a2f7f7f069d45",
}
SINGLE = (1,29,31,33,35,42,53,57,60,85,109,155,158,162,178,180,182,186,
          188,194,211,213,215,218,223,231,247,260,262,270,295,300)
FAMILY = tuple(range(157,163))
SCOPE = frozenset(SINGLE+FAMILY)
NS = "MultiplicationBudget.BReflection.TransferExtra."
MODULE = "BReflection.TransferExtra."
AX = "[propext, Classical.choice, Quot.sound]"


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(b):
    return sha256(b).hexdigest()


def load_decoder(root):
    path = root/"MonographV2/TransferIndex/replay.py"
    require(digest(path.read_bytes().replace(b"\r\n",b"\n")) == DECODER, "reference decoder")
    spec = importlib.util.spec_from_file_location("transfer_index", path)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    return driver


def content(raw):
    require(digest(raw) == ZIP, "history digest")
    with ZipFile(io.BytesIO(raw)) as z:
        files = z.namelist()
        require(len(files) == 1208 and files == sorted(set(files)), "history inventory")
        require(all(re.fullmatch(r"(?:src/BReflection/(?:TransferExtra/)?[A-Za-z0-9]+\.lean|"
                                 r"leanlogs/[A-Za-z0-9]+\.(?:strict\.ok|ok|log|checker\.log))", f)
                    for f in files), "archive member")
        return {k:z.read(k) for k in files}


def manifests(items, name):
    src = "src/BReflection/TransferExtra/"+name+".lean"
    obj = "objects/BReflection/TransferExtra/"+name+".olean"
    stem = "leanlogs/"+name
    names = [src,stem+".log"]
    terminal = "Part" not in name
    if terminal:
        names += [stem+".checker.log",stem+".ok"]
        require(items[stem+".checker.log"] == b"", name+" historical checker output")
    else:
        require(items[stem+".log"] == b"", name+" intermediate compiler output")
    if stem+".strict.ok" in items:
        names.append(stem+".strict.ok")
    hashes = {s:digest(items[s]) for s in names}
    obj_hash = None
    for s in names:
        if not s.endswith(".ok"):
            continue
        rows = items[s].decode().splitlines()
        pairs = [ln.split() for ln in rows]
        require(all(len(q)==2 and re.fullmatch("[0-9a-f]{64}",q[0]) for q in pairs), "record format")
        record = {k:h for h,k in pairs}
        expected = {"remaining70/"+k:hashes[k] for k in names
                    if not k.endswith(".ok") and not (s.endswith(".strict.ok") and k.endswith(".checker.log"))}
        saved = record.pop(obj, None)
        require(saved and record==expected and len(pairs)==len(expected)+1, name+" receipt")
        require(obj_hash is None or obj_hash==saved, name+" differing objects")
        obj_hash = saved
    return dict(files=hashes,object_sha256=obj_hash)


def source_graph(items, root):
    originals = {k[4:-5].replace("/","."):v for k,v in items.items() if k.startswith("src/")}
    support = root/"MonographV2/Finite/Lean/BReflection"
    for name,h in SUPPORT.items():
        value = (support/(name+".lean")).read_bytes().replace(b"\r\n",b"\n")
        require(digest(value)==h, name+" support digest")
        originals["BReflection."+name] = value
    graph, records, members = {}, {}, {"src/BReflection/TransferFamily.lean"}
    for m,raw in sorted(originals.items()):
        text = raw.decode()
        require(text.startswith("module\n") and not re.search(
            r"\b(?:axiom|sorry|sorryAx|admit|ofReduceBool|ofReduceNat|native_decide)\b",text),m)
        imports = re.findall(r"^(?:public )?import ([\w.]+)", text, re.M)
        require(imports and all(q.startswith("Mathlib.") or q in originals for q in imports),m+" import")
        graph[m] = [q for q in imports if q in originals]
        if m.startswith(MODULE):
            name = m[len(MODULE):]
            records[name] = manifests(items,name)
            members.update(records[name]["files"])
    require(set(items)==members,"unmatched file")
    order = list(TopologicalSorter(graph).static_order())
    seen = set()
    todo = [MODULE+f"Sys{i:03d}" for i in SINGLE]+[MODULE+"Family157"]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(graph[m])
    require(seen==set(order), "unreachable source")
    return originals,order,records


def exactly(regex, text, label):
    hits = re.findall(regex,text,flags=re.M)
    require(len(hits)==1,label)
    return hits[0]


def statement(d, archive, i, first, last, shared):
    group,tag,text = archive[i][:3]
    vs,ch,polys = text.split("\n",2)
    variables,p = vs.split(","),int(ch)
    n = len(variables)
    target = "afsnm" if i in (178,186) else "1"
    key = "family157" if shared else f"sys{i:03d}_{group}_{tag}"
    raw = d.words(exactly("^def "+key+r"_orig : List ℕ := \[([^\]]*)\]$",first,"original list"))
    if shared:
        require(i in FAMILY and n==7 and p==31,"family label")
        guard = f"{key}_guard{i}"
        raw.append(int(exactly(f"^def {guard} : ℕ := (0x[0-9a-fA-F]+)$",last,"guard"),0))
        fuel = 1048
        theorem = f"{key}_{i}_unit_ideal"
        goal = f"(1 : MvPolynomial (Fin 7) (ZMod 31)) ∈ rawIdeal 31 7 1048 ({key}_orig++[{guard}])"
    else:
        require(i in SINGLE,"system label")
        cert = re.escape(key) + r"_(?:cert : checkSystemDAG|finish : checkFinalTargets)"
        fuel = int(exactly("^lemma "+cert+f" {p} {n} "+r"(\d+) ",last,"checker parameters"))
        ideal = (f"Ideal.span {{g | ∃ raw ∈ {key}_orig, g = spolyToMvPoly {p} {n} "
                 f"(unpackSPoly {fuel} raw)}}")
        if target=="1":
            theorem = key+"_unit_ideal"
            goal = f"(1 : MvPolynomial (Fin {n}) (ZMod {p})) ∈ "+ideal
        else:
            theorem = key+"_dir_ideal"
            table = last.split("def "+key+"_targets",1)[-1].split("lemma "+key+"_finish",1)[0]
            mons = re.findall(r"^  \(\[\(([0-9]+), 1\)\],",table,re.M)
            require([int(x) for x in mons] == [32**variables.index(c) for c in target], "direction list")
            require(len(re.findall(r"^  \(",table,re.M))==len(target),"direction count")
            goal = f"∀ tc ∈ {key}_targets, spolyToMvPoly {p} {n} tc.1 ∈ "+ideal
    norm = " ".join(last.split())
    require(norm.count(f"theorem {theorem} : {goal} :=")==1, theorem+" ideal expression")
    require(last.splitlines().count("#print axioms "+theorem)==1, theorem+" print")
    decoded = [d.decode(x,n,p,fuel) for x in raw]
    expected = [d.parse_row(row,variables,p) for row in polys.split(",") if row.strip()]
    require(decoded==expected, theorem+" original generators")
    return dict(id=i,group=group,name=tag,variables=variables,characteristic=p,target=target,
                row_sha256=digest(text.encode()),equations=len(decoded),terms=sum(map(len,decoded)),
                fuel=fuel,theorem=NS+theorem,terminal_line=last[:last.index("theorem "+theorem)].count("\n")+1)

def recover(root, raw=None):
    d = load_decoder(root)
    archive = d.read_archive((root/"Monograph/ABC/ReviewB/bases.json.xz").read_bytes())
    previous = d.loads(d.pinned(d.HERE/"Evidence/HistoricalSystems.json",d.HISTORICAL))
    require(len(SCOPE)==36 and SCOPE <= set(previous["remaining"]), "baseline overlap")
    items = content((HERE/"History.zip").read_bytes() if raw is None else raw)
    src,order,records = source_graph(items,root)
    claims = {}
    for shared,indices in [(False,(i,)) for i in SINGLE]+[(True,FAMILY)]:
        stem = "Family157" if shared else f"Sys{indices[0]:03d}"
        last = src[MODULE+stem].decode()
        first = src.get(MODULE+stem+"Part000",src[MODULE+stem]).decode()
        report = []
        for i in indices:
            x = statement(d,archive,i,first,last,shared)
            x["module"] = MODULE+stem
            claims.setdefault(f"{i:03d}",[]).append(x)
            report.append("'"+x["theorem"]+"' depends on axioms: "+AX)
        log = items["leanlogs/"+stem+".log"].decode()
        require(" ".join(log.split())==" ".join(report),stem+" printed axioms")
    require(set(map(int,claims))==SCOPE,"case inventory")
    require({k for k,v in claims.items() if len(v)>1}=={"158","162"},"overlap")
    units = sum(v[0]["target"]=="1" for v in claims.values())
    require(units==34 and len(records)==393 and len(order)==397, "scope")
    return dict(original_archive=d.ARCHIVE,history=ZIP,order=order,claims=claims,records=records,
                sources={m:digest(buf) for m,buf in src.items()}),src,items


def inspect(root):
    index,src,items = recover(root)
    data = (json.dumps(index,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
    require(digest(data)==INDEX and (HERE/"Index.json").read_bytes()==data,"index mismatch")
    return index,src,items


def extract(folder, src, items, order):
    folder.mkdir(parents=True,exist_ok=False)
    for m in order:
        f = folder/"src"/Path(*m.split(".")).with_suffix(".lean")
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(src[m])
    for k,buf in items.items():
        if k.startswith("leanlogs/"):
            f = folder/k
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(buf)
    (folder/"order.txt").write_text("\n".join(order)+"\n",encoding="utf8",newline="\n")


INDEX = "b12767700a55aa6761b6ce33c2009a9370b60994b73b230acd72ce409c4d44f2"


if __name__=="__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo",type=Path,default=HERE.parent.parent)
    ap.add_argument("--extract",type=Path,help="write the proof sources and original logs in a fresh folder")
    args = ap.parse_args()
    index,src,items = inspect(args.repo)
    if args.extract:
        extract(args.extract,src,items,index["order"])
    rows = [v[0] for v in index["claims"].values()]
    print("Compared",len(rows),"original systems,",sum(r["equations"] for r in rows),
          "equations,",sum(r["terms"] for r in rows),"terms,",len(src),"sources.")
    print("Historical records only. 38 printed declarations cover 36 distinct systems.")
