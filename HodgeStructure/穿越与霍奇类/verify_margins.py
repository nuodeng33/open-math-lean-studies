"""Exact l-infinity displacement and distance from central hyperplanes."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import json

normal = json.loads((Path(__file__).resolve().parent/"integer_walls.json").read_text("utf8"))
labels = normal["triples"]
rows = normal["normals"]
def l1(v): return sum(map(abs, v))
def cross(x, y):
    a,b,c = x
    p,q,r = y
    return b*r-c*q, c*p-a*r, a*q-b*p
def dot(x, y): return sum(u*v for u,v in zip(x,y))

def triple(i,j,k):
    # Coefficients in the three rows representing a coordinate covector.
    a,b,c = rows[i],rows[j],rows[k]
    cols=cross(b,c),cross(c,a),cross(a,b)
    det=dot(a,cols[0])
    if not det: return
    norms=l1(a),l1(b),l1(c)
    for x in range(3):
        numer=[u[x] for u in cols]
        assert all(sum(n*r[y] for n,r in zip(numer,(a,b,c)))==
                   (det if y==x else 0) for y in range(3))
        yield Q(sum(abs(t)*n for t,n in zip(numer,norms)),abs(det)),(i,j,k),x,tuple(numer),det

def pair(i,j):
    a,b=rows[i],rows[j]
    assert any(cross(a,b))
    for x in range(3):
        u,v=b[x],-a[x]
        if not (u or v): continue
        w=tuple(u*s+v*t for s,t in zip(a,b))
        assert w[x]==0 and l1(w)
        yield Q(abs(u)*l1(a)+abs(v)*l1(b),l1(w)),(i,j),x,(u,v),w

def certify(full, shell):
    """Produce primal integer directions for all cones; no optimization library."""
    from itertools import product
    dpath=Path(__file__).resolve().parent.parent/"结构竞态与霍奇几何"/"chambers.json"
    data=json.loads(dpath.read_text(encoding="utf8"))
    assert data["triples"]==labels
    chambers={u for b,z in data["edges"] for u in (b,b|z)}
    # Represent an equality intersection by a multiple v. Denominator |D|.
    def solve(a,b,c,aa,bb,cc):
        M=cross(b,c),cross(c,a),cross(a,b)
        D=dot(a,M[0])
        if not D:return None
        v=tuple((1 if D>0 else -1)*sum(w*t[h] for w,t in zip((aa,bb,cc),M))
                for h in range(3))
        assert tuple(dot(t,v) for t in (a,b,c))==tuple(abs(D)*q for q in (aa,bb,cc))
        return v,abs(D)
    def visit(indices, vertices, good, sol):
        if sol is None: return
        v,D=sol
        mags=[dot(v,rows[i]) for i in indices]
        if not all(abs(a)>=D*l1(rows[i]) for a,i in zip(mags,indices)):return
        key=sum(1<<i for a,i in zip(mags,indices) if a>0)
        assert key in vertices
        cost=Q(max(map(abs,v)),D)
        good[key]=min(cost,good.get(key,cost))
    norms=[l1(r) for r in rows]
    verified={}
    for sub in combinations(range(35),3):
        ix=tuple(rows[i] for i in sub)
        for signs in product((-1,1),repeat=3):
            visit(range(35),chambers,verified,
                  solve(*ix,*(s*norms[i] for s,i in zip(signs,sub))))
    assert set(verified)==chambers and max(verified.values())==1/full
    print("Full chambers checked",len(verified),"binding",sum(x==1/full for x in verified.values()))
    checked=0
    probes=[]
    for bits,mask,star in data["vertices"]:
        indices=[i for i in range(35) if (mask>>i)&1]
        verified={}
        vertices={v&mask for v in star}
        for i,j in combinations(indices,2):
            for a,b in combinations(range(3),2):
                for s,t,u in product((-1,1),repeat=3):
                    c=tuple(int(q==a)+s*int(q==b) for q in range(3))
                    visit(indices,vertices,verified,
                          solve(rows[i],rows[j],c,t*norms[i],u*norms[j],0))
        assert set(verified)==vertices
        probes.extend(verified.values())
        checked+=len(verified)
    assert checked==3640 and max(probes)==1/shell
    print("Signed local sectors checked",checked,"binding",sum(x==1/shell for x in probes))
    print("PASS")

def main():
    if not __debug__: raise RuntimeError("run without -O")
    for f,n in ((pair,2),(triple,3)):
        ratios=sorted((val for seq in combinations(range(35),n) for val in f(*seq)),reverse=True)
        worst=ratios[0][0]
        opt=[v for v in ratios if v[0]==worst]
        print("rank",n,"normalized margin",1/worst,"local tests",len(ratios),
              "number of maximizing indices",len(opt))
        assert len(opt)==1 and 1/worst==(Q(43,16003) if n==2 else Q(9,1956565))
        for k,inds,x,ns,r in opt[:4]:
            print([labels[i] for i in inds],x,ns,r,[rows[i] for i in inds])

    certify(Q(9,1956565),Q(43,16003))

if __name__ == "__main__": main()
