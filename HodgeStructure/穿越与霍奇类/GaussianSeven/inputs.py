"""Normalize published class data and verify the attached tables.
The reconstruction mode reads a local zip. No third-party program is run.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import gcd,lcm
from zipfile import ZipFile
import json,sys
if not __debug__: raise SystemExit("Run without -O")
DIR=Path(__file__).parent
PUB="09d026368ffd763bf0a28f8eb58ade5ff6730d08a98e3b98c4c256fb4508684c"
TABLES=("E8","D6","D4")
CLASSES={"E8":(5,170,26),"D6":(30,24,11),"D4":(26,7,2)}
COEF={"E8":F(1),"D6":-F(1,4),"D4":F(5,96)}
SPECTRA=([4,4],[2,3,2,1],[7,1])
ORDERS=(1393459200,46080,384)

def packed(a):
    return json.dumps(a,ensure_ascii=False,separators=(',',':')).encode()+b'\n'

def rebuild(archive):
    archive=Path(archive)
    assert sha256(archive.read_bytes()).hexdigest()==PUB
    z=ZipFile(archive)
    def get(suffix):
        names=[k for k in z.namelist() if k.endswith('/'+suffix)]
        assert len(names)==1
        return json.loads(z.read(names[0]))
    def normalize(record,spectra,inverse):
        chars=[[[int(a),int(b)] for a,b in row] for row in record["irr"]]
        assert record["orders"]==list(map(len,spectra))
        return dict(group_order=record["group_order"],sizes=record["class_sizes"],
                    inverse=inverse,spectra=spectra,characters=chars,weights=record["rho_a"])
    e8=get("chartable_packet.json")
    data={"E8":normalize(e8,e8["rho_eigen_mult"],[k-1 for k in e8["inverse_class"]])}
    bridge=get("subgroup_spectral_bridge.json")["groups"]
    flats=get("flats_out2.json")["orbits"]
    small=[]
    for rec in flats:
        if rec.get("skip"):continue
        tag=f"dim{rec['dim']}_lines{rec['nlines']}"
        spectra=next(g["spectra"] for g in bridge if g["tag"]==tag)
        out={k:rec[k] for k in ("dim","nlines","orbit_size","c","root_class","refl_classes")}
        out["representatives"]=[[[int(x)+int(y) for x,y in row] for row in mat] for mat in rec["reps"]]
        out["imaginary"]=[any(int(y) for row in m for x,y in row) for m in rec["reps"]]
        for mat,imag in zip(rec["reps"],out["imaginary"]):
            assert all(int(x if imag else y)==0 for row in mat for x,y in row)
        out["spectra"]=spectra
        small.append(out)
        hits=[j+1 for j,x in enumerate(spectra) if x==SPECTRA[1]]
        if hits:
            name={(1,30):"D6",(2,12):"D4"}[rec["dim"],rec["nlines"]]
            b,c,r=CLASSES[name]
            assert hits==[c] and r-1 in rec["refl_classes"] and b-1==rec["root_class"]
            t=get("pk2_"+tag+".json")
            assert t["group_order"]==rec["group_order"] and t["class_sizes"]==rec["class_sizes"]
            data[name]=normalize(t,spectra,rec["inverse_class"])
    data["small"]=small
    return data

def read():
    return json.loads((DIR/"tables.json").read_bytes())

def weights(m):
    n=len(m)
    return sum(F(a*j*(n-j),2*n*n) for j,a in enumerate(m))

def test():
    d=read()
    for name,order in zip(TABLES,ORDERS):
        rec=d[name]; sp=rec['spectra']; sz=rec['sizes']; inv=rec["inverse"]
        ch=rec['characters']; n=len(sp)
        assert len(ch)==len(inv)==len(sz)==n
        assert all(len(row)==n for row in ch)
        assert rec["group_order"]==sum(sz)==order
        assert all(sum(v)==8 and min(v)>=0 for v in sp)
        assert all(sp[inv[j]]==[v[0]]+v[:0:-1] for j,v in enumerate(sp))
        assert all(sz[inv[j]]==sz[j] and inv[inv[j]]==j for j in range(n))
        assert list(map(weights,sp))==list(map(F,rec["weights"]))
        assert all((order%a)==0 and a>0 for a in sz)
        for j,k in enumerate(CLASSES[name]):assert sp[k-1]==SPECTRA[j]
        assert [j+1 for j,s in enumerate(sp) if s==SPECTRA[1]]==[CLASSES[name][1]]
        assert all(row[0][1]==0 and row[0][0]>0 for row in ch)
        assert all(row[inv[j]]==[a,-b] for row in ch for j,(a,b) in enumerate(row))
        assert all((sz[j]*a)%row[0][0]==0 and (sz[j]*b)%row[0][0]==0
                   for row in ch for j,(a,b) in enumerate(row))
        for i,row in enumerate(ch):
            v=[(k,sz[k]*a,sz[k]*b) for k,(a,b) in enumerate(row) if a or b]
            for j in range(i+1):
                r=ch[j]
                assert sum(a*r[k][0]+b*r[k][1] for k,a,b in v)==(order if j==i else 0)
                assert sum(b*r[k][0]-a*r[k][1] for k,a,b in v)==0
        print(name,"order",order,"classes",n,"all inner products and weights verified")
    print("Table SHA-256",sha256(packed(d)).hexdigest())

if __name__=="__main__":
    if len(sys.argv)==2:
        assert packed(rebuild(sys.argv[1]))==(DIR/"tables.json").read_bytes()
        print("Published archive and normalized data agree")
    test()
