"""Read-only source planner and exact Lean source restorer for Python 3.11.

No Git command, Lean executable, repository Python code or network access
is needed. Input packages are addressed relative to the repository root.
"""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import zlib

CASES = ("CF236","CF249","NW226","NW238","NW252","CF002","CF003","NW020","NW028","NW041")
TIED = CASES[5:]
SOURCE = {
    "CF236":"FiniteJobs","CF249":"FiniteJobs","CF002":"FiniteJobs",
    "CF003":"LargeJobs","NW252":"LargeJobs",
    "NW226":"WideJobs","NW238":"WideJobs","NW020":"WideJobs","NW028":"WideJobs","NW041":"WideJobs"}
COUNTS = dict(zip(CASES,(34,63,30,37,67,49,147,31,58,36)))
PLANS = {
    "FiniteJobs":"ebf53fd8258d123b240fe31da3a3844ff1e9ffd9fdbb3d8960aee0f0510b4b6c",
    "LargeJobs":"e0b9664cf1cb6fe41a2081143baa72e8011489faf81bfec25fdb117fa513322c",
    "WideJobs":"fa9bd8704c5908ad9b39ed478777a0f26d2e81881893a6efa24234016b00fad4"}
SPLIT = {
    "NW028":("4f1a176d2dd4ba9a39beff6b45fdc58df8be8421a2e265b1b8b8656cbfeca932",43,141),
    "NW238":("71b5262af00cd309cbc7875b83cbb6d00e239b5c38f599842f462d172ad95ad6",22,84),
    "NW252":("92524fd5708745001a37a0b8ecd5714117bd23ffdba0a3b8f34f8dc5727d7299",52,203)}
DRIVER = "117e2df7f28015e98d40ba4fe0bda0fef5c53b8e2328079bee7f953f5f550431"
ARCHIVE = "cca8df5b76532e71f2e042c1260a9d079fba1942805f36d10daa663f7c41a425"
LEAN = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
EXTRA = {
    "BReflection.TransferSoundness":("Finite","3be62d7a5711fd730e06bd26484cd73392321cbd5accc72f91965808cad4f8f7"),
    "BReflection.TransferChunk":("Finite","a160fe2384371d05f6da0038373811d0c8be991a60cfb073ec6aba9298305e93"),
    "BReflection.TransferChunkSoundness":("Finite","ebc5020c6cd40c7656c904933821d2bbfe1521424fb1444ee66a2f7f7f069d45"),
    "BReflection.TransferWideSoundness":("Chapter03","bb0dab12fbfcc9f1f81b5979f9254b53bcfb6db3a6b159d48fc39aa8bec6baee"),
    "BReflection.TransferFamily":("Chapter03","5caab6b90e711b3912a9a93ad5e40a38a25ccac351eb2a025be62827a8b245fb"),
    "TiedBig.Words":("TiedBigJobs","21a942cee32c1fbd4bbe4274d0d5007e1060a0e6d722da8a42fd6e2adee0cde9"),
    "TiedBig.Bridge":("TiedBigJobs","bef527682f2a1cfe86e9e71b22a05d688760b612b1d9e6da898695b303bb1823"),
    "TiedBig.Case002":("TiedBigJobs","ea9036af99ef16519c9b1569f6f4a67b75b9ea50ff11cdc2222f3cdc86382e84"),
    "TiedBig.Case003":("TiedBigJobs","a71fe615db2f3a8590cbbaa8f55c478c9712f541e57d20905e2b6d122b4309b5"),
    "TiedBig.Case020":("TiedBigJobs","3308640e4f917bfc9fde3996cd67d39f77be2a01b7f9d045230dce04ff559d1d"),
    "TiedBig.Case028":("TiedBigJobs","72ca281f2464a22d69bfdb716e7335f4545e8639f88560531d7e0f7e44c31a88"),
    "TiedBig.Case041":("TiedBigJobs","d330e493535f7272a6586bce491c0965172c7fa402bc71a9c43de7ae14b3b807"),
    "TiedBig.All":("TiedBigJobs","514ba0db9f660d50d11dc1efbd0cbca1640d6cbb35ce08f85e7efff54ac0b038")}
IMPORT = re.compile(rb"(?m)^(?:(?:public|private|meta) +)*import +(?:all +)?([A-Za-z0-9_.]+)[ \t]*\r?$")
MODES = ("exact","tied","split")
V = "MonographV2/"
RESERVED = {"CON","NUL","AUX","PRN",*("COM"+str(n) for n in range(10)),*("LPT"+str(n) for n in range(10))}

def require(ok,why):
    if not ok:raise ValueError(why)

def digest(buf):return hashlib.sha256(buf).hexdigest()

def select(cases="all"):
    if isinstance(cases,str):cases=cases.split(",")
    cases=list(cases)
    if cases==["all"]:return list(CASES)
    if cases==["tied"]:return list(TIED)
    result=[]
    for raw in cases:
        require(isinstance(raw,str),"case must be a name")
        item=raw.removesuffix(".Final")
        if re.fullmatch(r"[0-9]{3}",item):
            item=next((k for k in CASES if k[2:]==item),None)
        require(item in CASES and item not in result,"unknown or repeated case "+repr(raw))
        result.append(item)
    require(result,"empty selection")
    return result

def parts(k,mode):
    return mode=="split" and k in SPLIT or mode=="tied" and k=="NW028"

def sparse_paths(cases="all",mode="exact"):
    """Cone-mode directories for the archives and MonographV2/WindowsBoost itself."""
    require(mode in MODES,"mode")
    dirs=set()
    for k in select(cases):
        folder=SOURCE[k]
        dirs.add("Finite/Lean/BReflection" if k.startswith("CF")else "Chapter03/Lean/BReflection")
        dirs.add(folder+"/Lean/"+k)
        if folder!="FiniteJobs":dirs.add(folder+"/Proofs/"+k)
        if parts(k,mode):dirs.add("SplitReceipts/Evidence")
        if mode=="tied" and k in TIED:
            dirs.update(("TiedBigJobs/Lean/TiedBig","Finite/Lean/BReflection","Chapter03/Lean/BReflection"))
    dirs.add("WindowsBoost")
    return sorted(V+n for n in dirs)

def module_path(m):
    require(isinstance(m,str) and len(m)<150,"module name")
    tokens=m.split(".")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*",n) and n.upper() not in RESERVED for n in tokens),m+" invalid segment")
    return "/".join(tokens)+".lean"

def ordinary(p):
    s=os.lstat(p)
    require(not stat.S_ISLNK(s.st_mode) and not (getattr(s,"st_file_attributes",0)&0x400),"link or reparse point "+str(p))
    return s

def load(root,relative,limit=8_000_000):
    q=root
    for part in relative.split("/"):
        require(re.fullmatch(r"[A-Za-z0-9_.-]+",part) and part not in (".",".."),"bad input path")
        q=q/part
        s=ordinary(q)
    require(stat.S_ISREG(s.st_mode)and 0<s.st_size<=limit,str(q)+" size")
    data=q.read_bytes()
    require(len(data)==s.st_size,"changed source "+relative)
    return data.replace(b"\r\n",b"\n")

def expand64(buf,size):
    require(0<size<=50_000_000,"size bound")
    dec=zlib.decompressobj()
    data=dec.decompress(base64.b64decode(buf,validate=True),size+1)
    require(0<len(data)<=size and dec.eof and not dec.unconsumed_tail and not dec.unused_data,"bad compressed payload")
    return data

def imports(src):return [n.decode("ascii")for n in IMPORT.findall(src)]

def raw_source(repo,item):
    path=item["input"];buf=load(repo,path,18_000_000)
    if "archive" in item:
        require(digest(buf)==item["archive"],path+" compressed digest")
        buf=expand64(b"".join(buf.split()),item["size"])
    require(buf.startswith(b"module\n")and buf.endswith(b"\n")and digest(buf)==item["normalized"],path+" source")
    if item.get("size"):require(len(buf)==item["size"],path+" length")
    if item["last_crlf"]:buf=buf[:-1]+b"\r\n"
    require(digest(buf)==item["compiled"] and imports(buf)==item["imports"],path+" exact bytes or imports")
    return buf

def plan_path(name):return V+name+"/Plan.json"

def source_item(m,meta,family):
    p=module_path(m)
    root=meta.get("root")
    if family=="FiniteJobs":root="Finite" if m.startswith("BReflection.")else "here"
    require(root in ("Finite","Chapter03","here","proof"),m+" storage class")
    group=family if root in ("here","proof")else root
    item=dict(input=V+group+("/Proofs/"+p+".txt"if root=="proof"else "/Lean/"+p),
              compiled=meta["compiled"],normalized=meta["source"],last_crlf=meta["last_crlf"],imports=meta["imports"])
    if "size"in meta:item["size"]=meta["size"]
    if root=="proof":item["archive"]=meta["archive"]
    return item

def receipt_path(k):return V+"SplitReceipts/Evidence/"+k[2:]+".b64"

def split_record(repo,k):
    h,count,expected=SPLIT[k]
    raw=load(repo,receipt_path(k),2_000_000).strip()
    require(digest(raw)==h,k+" split receipt")
    data=json.loads(expand64(raw,32_000_000))
    require(data["identity"]["driver"]==DRIVER and data["identity"]["plan"]==PLANS[SOURCE[k]],k+" split driver")
    require(len(data["cuts"])==count and len(data["order"])==expected and
            set(data["objects"])==set(data["order"]) and all(v==0 for v in data["exit"].values()),k+" split status")
    return data

def divided(m,body,ends):
    """Reproduce exactly the public SplitJobs partitions and verify their inverse."""
    require(re.fullmatch(r"NW\d{3}\.Block\d{4}",m) and type(ends)is list and ends,"invalid partition "+m)
    ls=body.splitlines(keepends=True);front=ls[:7];rows=ls[7:-1]
    require(len(front)==7 and front[0]==b"module\n" and front[1].startswith(b"public import ") and
            front[2]==b"@[expose] public section\n" and front[3].startswith(b"namespace ") and
            front[4].startswith(b"open ") and all(x.startswith(b"set_option ")for x in front[5:])and
            ls[-1].strip()==b"end "+front[3][10:].strip(),m+" header")
    require(rows and len(rows)%2==0 and all(x.startswith(b"def "if i%2==0 else b"lemma ") for i,x in enumerate(rows)),m+" declarations")
    saved=bytearray(b"".join(front));start=0
    for end in ends:
        require(type(end)is int and start<end<=len(rows)//2,m+" boundary")
        name=m if end==len(rows)//2 else m+f"Part{end:04d}"
        parent=front[1]if start==0 else f"public import {m}Part{start:04d}\n".encode("ascii")
        region=b"".join(rows[2*start:2*end])
        chunk=front[0]+parent+b"".join(front[2:])+region+ls[-1]
        saved.extend(region)
        yield name,chunk
        start=end
    require(2*start==len(rows)and bytes(saved)+ls[-1]==body,m+" source reconstruction")

def plan(repo,cases="all",mode="exact"):
    """Return only validated metadata. Source bytes are checked by check() or restore()."""
    require(mode in MODES,"unknown mode")
    repo=Path(repo).resolve(strict=True)
    chosen=select(cases);all_sources={};roots=[];entries={};plans={};archives=set();expected={};pins=None
    def existing(family):
        nonlocal pins
        if family not in plans:
            file=plan_path(family);buf=load(repo,file)
            require(digest(buf)==PLANS[family],family+" plan digest")
            obj=json.loads(buf)
            require(obj["lean"]==LEAN and obj["mathlib"]==MATHLIB and obj["archive"]==ARCHIVE,family+" pins")
            if pins is None:pins=obj["pins"]
            require(obj["pins"]==pins,family+" dependency pins")
            plans[family]=obj;archives.add(file)
        return plans[family]
    def put(m,record):
        module_path(m)
        if m in all_sources:
            old=all_sources[m]
            require((record["sha256"],record["imports"])==(old["sha256"],old["imports"]),m+" conflicting module")
        else:all_sources[m]=record
    def ordinary_item(n,raw):
        return dict(module=n,path=module_path(n),sha256=raw["compiled"],compiled=raw["compiled"],imports=raw["imports"],original=n,archive=raw)
    for k in chosen:
        family=SOURCE[k];obj=existing(family);case=obj["jobs"][k[2:]]
        require(case["index"]==int(k[2:]) and case["endpoint_module"]==k+".Final" and len(case["order"])==COUNTS[k],k+" order")
        rec=split_record(repo,k)if parts(k,mode)else None
        if rec:archives.add(receipt_path(k))
        line=[];cuts=rec["cuts"]if rec else {}
        for m in case["order"]:
            require(m.startswith((k+".","BReflection.")),m+" origin")
            raw=source_item(m,obj["sources"][m],family)
            if m in cuts:
                ends=cuts[m]
                require(ends and all(type(q)is int and 0<q for q in ends) and ends==sorted(set(ends))and len(raw["imports"])==1,m+" split layout")
                prior=raw["imports"]
                for i,stop in enumerate(ends):
                    n=m if i==len(ends)-1 else m+f"Part{stop:04d}"
                    h=rec["objects"][n]["src"]
                    put(n,dict(module=n,path=module_path(n),sha256=h,compiled=h,imports=prior,
                               original=m,archive=raw,cuts=ends,part=i))
                    line.append(n);prior=[n]
            else:
                put(m,ordinary_item(m,raw));line.append(m)
        if rec:
            require(line==rec["order"] and set(cuts)<=set(case["order"]),k+" identity")
            for m in line:
                src=all_sources[m];before=rec["objects"][m]
                require(src["sha256"]==before["src"]==before["src_after"] and
                        {x for x in src["imports"]if not x.startswith("Mathlib.")}==set(before["imports"]),m+" receipt")
        roots.append(k+".Final")
        entries[k]=dict(order=line,original_order=case["order"],root=roots[-1],target=case["goals"],
            row_sha256=case["row_sha256"],family=family,split=SPLIT[k][0]if rec else None)
    linked=[k for k in TIED if k in chosen]if mode=="tied"else []
    if linked:
        extra=[m for m in EXTRA if m.startswith("BReflection.")]
        extra.extend(["TiedBig.Words","TiedBig.Bridge",*("TiedBig.Case"+k[2:] for k in linked)])
        if len(linked)==5:extra.append("TiedBig.All")
        for m in extra:
            folder,h=EXTRA[m];path=V+folder+"/Lean/"+module_path(m)
            buf=load(repo,path)
            require(digest(buf)==h,m+" explicit input")
            raw=dict(input=path,compiled=h,normalized=h,last_crlf=False,imports=imports(buf),size=len(buf))
            put(m,ordinary_item(m,raw))
        roots.extend(["TiedBig.All"]if len(linked)==5 else ["TiedBig.Case"+k[2:]for k in linked])
    order=[];visiting=set();done=set()
    def visit(n):
        if n.startswith("Mathlib.")or n=="Lean"or n in done:return
        require(n in all_sources and n not in visiting,n+" missing or circular")
        visiting.add(n)
        for d in all_sources[n]["imports"]:visit(d)
        visiting.remove(n);done.add(n);order.append(n)
    for m in roots:visit(m)
    require(done==all_sources.keys()and len({m.casefold()for m in done})==len(done),"closure or filename collision")
    src={m:all_sources[m]for m in order}
    for m,item in src.items():
        archives.add(item["archive"]["input"])
        item["deps"]=[x for x in item["imports"]if x in src]
    return dict(version=1,mode=mode,selected=chosen,roots=roots,order=order,sources=src,cases=entries,
        packages=pins,lean=LEAN,mathlib=MATHLIB,archive=ARCHIVE,required=sorted(archives),
        hashes={n:s["sha256"]for n,s in src.items()})

def paths(repo,cases="all",mode="exact"):
    return plan(repo,cases,mode)["required"]

def modules(repo,manifest):
    root=Path(repo).resolve(strict=True)
    parent=None;children={}
    for m in manifest["order"]:
        row=manifest["sources"][m]
        if "cuts"in row:
            if row["original"]!=parent:
                parent=row["original"]
                children=dict(divided(parent,raw_source(root,row["archive"]),row["cuts"]))
            buf=children[m]
        else:buf=raw_source(root,row["archive"])
        require(digest(buf)==row["sha256"] and imports(buf)==row["imports"],m+" resulting bytes")
        yield m,buf

def new_workspace(out):
    base=Path(os.path.abspath(os.fspath(out)))
    require(base.parent!=base,"refuse filesystem root")
    # Never follow a symlink or a Windows junction into the destination.
    for d in [*reversed(base.parents),base]:
        if not os.path.lexists(d):d.mkdir()
        require(stat.S_ISDIR(ordinary(d).st_mode),"not a directory "+str(d))
    require(not any(base.iterdir()),"destination must be empty")
    return base

def check(repo,cases="all",mode="exact",src=None):
    q=plan(repo,cases,mode);sizes={}
    for m,buf in modules(repo,q):
        sizes[m]=len(buf)
        if src is not None:
            f=Path(src)/module_path(m)
            require(stat.S_ISREG(ordinary(f).st_mode)and f.read_bytes()==buf,m+" different from local source")
    q["sizes"]=sizes
    return q

def restore(repo,cases,out,mode="exact"):
    """Write only new .lean files directly under an empty output source root."""
    q=plan(repo,cases,mode)
    root=new_workspace(out);sizes={}
    for m,buf in modules(repo,q):
        f=root
        for part in module_path(m).split("/")[:-1]:
            f=f/part
            if not os.path.lexists(f):f.mkdir()
            require(stat.S_ISDIR(ordinary(f).st_mode),"directory changed")
        f=f/module_path(m).split("/")[-1]
        require(f.resolve().is_relative_to(root) and not os.path.lexists(f),m+" unsafe destination")
        with f.open("xb")as stream:stream.write(buf)
        require(stat.S_ISREG(ordinary(f).st_mode)and digest(f.read_bytes())==q["hashes"][m],m+" write-back")
        sizes[m]=len(buf)
    q["sizes"]=sizes
    return q

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,default=Path(__file__).resolve().parents[2])
    p.add_argument("--case",default="all")
    p.add_argument("--mode",choices=MODES,default="exact")
    g=p.add_mutually_exclusive_group()
    g.add_argument("--output",type=Path)
    g.add_argument("--check",action="store_true")
    g.add_argument("--compare",type=Path)
    g.add_argument("--sparse",action="store_true")
    g.add_argument("--files",action="store_true")
    p.add_argument("--json",action="store_true")
    args=p.parse_args()
    if args.sparse:
        print(*sparse_paths(args.case,args.mode),sep="\n");return
    if args.files:
        print(*paths(args.repo,args.case,args.mode),sep="\n");return
    if args.output is not None:q=restore(args.repo,args.case,args.output,args.mode)
    elif args.compare or args.check:q=check(args.repo,args.case,args.mode,args.compare)
    else:q=plan(args.repo,args.case,args.mode)
    if args.json:print(json.dumps(q,ensure_ascii=True,separators=(",",":")))
    else:
        print("RESTORED"if args.output else "CHECKED"if "sizes"in q else "PLAN",args.mode,
          len(q["order"]),"modules",len(q["required"]),"inputs",sum(q.get("sizes",{}).values()),"verified bytes")
        for k,e in q["cases"].items():print(k,len(e["order"]),q["hashes"][e["root"]])
if __name__=="__main__":main()
