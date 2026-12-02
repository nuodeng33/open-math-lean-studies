"""Check both generated Lean Bézout certificates; --write regenerates the data."""
from argparse import ArgumentParser
from pathlib import Path
import json
from five_residue_rur import divrem,plus,times


def nat_times(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def data(root,source,prime):
    doc=json.loads((root/source).read_text(encoding="utf-8"))
    assert doc.get("prime",doc.get("p"))==prime
    moduli=[e["modulus"] for e in doc["entries"]]
    assert all(m[-1]==1 for m in moduli)
    f=[1]
    for m in moduli:
        f=nat_times(f,m)
    df=[i*f[i] for i in range(1,len(f))]
    a,b=[x%prime for x in f],[x%prime for x in df]
    u,v,w,z=[1],[],[],[1]
    while b:
        q,r=divrem(a,b,prime)
        a,b=b,r
        u,v=v,plus(u,times(q,v,prime),-1,prime)
        w,z=z,plus(w,times(q,z,prime),-1,prime)
    assert len(a)==1
    unit=[pow(a[0],-1,prime)]
    u,w=times(u,unit,prime),times(w,unit,prime)
    uf,wd=nat_times(u,f),nat_times(w,df)
    assert len(uf)==len(wd)
    carry=[x+y-int(i==0) for i,(x,y) in enumerate(zip(uf,wd))]
    assert all(a>=0 and a%prime==0 for a in carry)
    rows=[("moduli","List (List ℕ)",[m[:-1] for m in moduli]),
          ("euclidU","List ℕ",u),("euclidV","List ℕ",w),
          ("carry","List ℕ",[a//prime for a in carry])]
    return "\n".join("def "+n+" : "+ty+" := "+str(v) for n,ty,v in rows)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    root=Path(__file__).parent
    path=root/"RurSupport.lean"
    content=path.read_text(encoding="utf-8")
    for name,source,prime in [("GENERATED","five-third-rur.json",1009),
                              ("D1 GENERATED","d1-820-rur.json",65521)]:
        start,end="-- BEGIN "+name+"\n","-- END "+name+"\n"
        before,old=content.split(start)
        old,after=old.split(end)
        new=data(root,source,prime)+"\n"
        if args.write:
            content=before+start+new+end+after
        else:
            assert old==new
            print("Lean moduli and integer Bezout certificate match",source)
    if args.write:
        path.write_text(content,encoding="utf-8")


if __name__=="__main__":
    main()
