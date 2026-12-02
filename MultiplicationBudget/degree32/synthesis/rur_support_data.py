"""Check generated Lean data against the seven RUR moduli; --write regenerates it."""
from argparse import ArgumentParser
from pathlib import Path
import json
from five_residue_rur import P,divrem,plus,times


def nat_times(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def data(root):
    doc=json.loads((root/"five-third-rur.json").read_text(encoding="utf-8"))
    moduli=[e["modulus"] for e in doc["entries"]]
    assert all(m[-1]==1 for m in moduli)
    f=[1]
    for m in moduli:
        f=nat_times(f,m)
    df=[i*f[i] for i in range(1,len(f))]
    a,b=[x%P for x in f],[x%P for x in df]
    u,v,w,z=[1],[],[],[1]
    while b:
        q,r=divrem(a,b)
        a,b=b,r
        u,v=v,plus(u,times(q,v),-1)
        w,z=z,plus(w,times(q,z),-1)
    assert len(a)==1
    u,w=times(u,[pow(a[0],-1,P)]),times(w,[pow(a[0],-1,P)])
    uf,wd=nat_times(u,f),nat_times(w,df)
    assert len(uf)==len(wd)
    carry=[x+y-int(i==0) for i,(x,y) in enumerate(zip(uf,wd))]
    assert all(a>=0 and a%P==0 for a in carry)
    rows=[("moduli","List (List ℕ)",[m[:-1] for m in moduli]),
          ("euclidU","List ℕ",u),("euclidV","List ℕ",w),
          ("carry","List ℕ",[a//P for a in carry])]
    return "\n".join("def "+n+" : "+ty+" := "+str(v) for n,ty,v in rows)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    root=Path(__file__).parent
    path=root/"RurSupport.lean"
    before,old=path.read_text(encoding="utf-8").split("-- BEGIN GENERATED\n")
    old,after=old.split("-- END GENERATED\n")
    new=data(root)+"\n"
    if args.write:
        path.write_text(before+"-- BEGIN GENERATED\n"+new+"-- END GENERATED\n"+after,encoding="utf-8")
    else:
        assert old==new
        print("Lean RUR moduli and integer Bezout certificate match the JSON.")


if __name__=="__main__":
    main()
