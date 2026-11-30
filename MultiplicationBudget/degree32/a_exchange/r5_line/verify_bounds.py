"""Verify transverse boundary witnesses; optionally replay the three mixed volumes with Gfan."""
from argparse import ArgumentParser
from itertools import permutations
import json
import subprocess
from verify import ROOT, poly


def main(executable):
    envelope=json.loads((ROOT/"support-bounds.json").read_text())
    data=json.loads((ROOT/"boundary.json").read_text())
    supports=envelope["horizontal_132_before_boundary"]["supports"]
    assert all(set(tuple(m) for m,c in row) <= set(map(tuple,full))
               for row,full in zip(data["rows"],supports))
    for count, rec in data["points"].items():
        h=poly(rec["modulus"]);pt=list(map(poly,rec["point"]))
        assert h.degree()==int(count) and h.gcd(h.derivative())==1
        assert not pt[-1] and all(v.gcd(h)==1 for v in pt[:4])
        chart=[]
        for terms,full in zip(data["rows"],supports):
            def coordinate(m):
                k,u,w,l,g=m
                return (k,w,l,g,u+w-g) if count=="3" else (u,w,l,g,k-g)
            low=min(coordinate(m)[-1] for m in full)
            assert any(coordinate(m)[-1]>low for m in full)
            chart.append([(e[:4]+(e[4]-low,),c) for e,c in
                          ((coordinate(m),c) for m,c in terms)])
        def evaluate(row,j=None):
            total=poly([])
            for indices,c in row:
                exps=list(indices)
                if j is not None:
                    c*=exps[j]
                    if not c:continue
                    exps[j]-=1
                if exps[4]:continue
                v=poly([c])
                for z,e in zip(pt[:4],exps[:4]):
                    if e:v=v*z.pow_mod(e,h)%h
                total+=v
            return total%h
        assert all(not evaluate(row) for row in chart)
        jac=[[evaluate(row,j) for j in range(5)] for row in chart]
        det=poly([])
        for perm in permutations(range(5)):
            v=poly([(-1)**sum(i>j for k,i in enumerate(perm) for j in perm[k+1:])])
            for i,j in enumerate(perm):v=v*jac[i][j]%h
            det+=v
        assert det%h==poly(rec["det"]) and det.gcd(h)==1
    print("Boundary witnesses: all four torus boundary points are simple, including the normal direction.")
    if executable:
        for label,rec in envelope.items():
            feed="{"+",".join("{"+",".join("("+",".join(map(str,m))+")" for m in row)+"}"
                              for row in rec["supports"])+"}"
            value=int(subprocess.check_output([executable,"_mixedvolume","--vectorinput","-j","1"],
                                              input=feed.encode("ascii"),timeout=120))
            assert value==rec["volume"]
            print(label,value)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--gfan",help="Optional path to a Gfan executable.")
    main(parser.parse_args().gfan)
