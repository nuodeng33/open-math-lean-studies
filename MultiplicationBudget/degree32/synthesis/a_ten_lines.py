"""Finite and transverse degree-ten A limits. All arithmetic exact."""
import json
from pathlib import Path
from itertools import permutations
from flint import nmod_poly,nmod_mat
from flint import fmpq_mpoly_ctx
ctx=fmpq_mpoly_ctx.get(tuple(["a","b","c","v"]+["s"+str(i) for i in range(2,17)]+['r'+str(i) for i in range(15,2,-1)]))
a,b,c,v,*rest=ctx.gens()
one=ctx.constant(1)
S=[one,0*one]+rest[:15]
R=rest[15:]
p,q,j=S[2],S[3],S[5]

def ts(S,R):
 h=[one]; d=[one,0*one,a,b,c]
 for i in range(1,18):
  co=sum((d[j]*S[i-j] for j in range(5) if 0<=i-j<=16),0*one)
  if i>=5:co-=v*R[i-5]
  hv=sum((d[j]*d[i-12-j] for j in range(5) if 0<=i-12-j<5),0*one)
  h.append(((co*v+hv/4 if i>=12 else co)-sum((h[j]*h[i-j]*(v if i>=12 and max(j,i-j)<12 else 1) for j in range(1,i)),0*one))/2)
 return h

h=ts(S,R)

def system(special=False):
    fs=[h[11],h[12],h[13]//v,h[15]]
    if not special:
        return fs
    args=list(ctx.gens())
    args[1]=q
    return [fs[i].compose(*args) for i in (0,2,3)]


def cert(special,data):
    ss,rr=data[0]
    p0,q0,j0=ss[2],ss[3],ss[5]
    entry=data[1+int(special)]
    size=49 if special else 236
    ids=[0,2,3] if special else [0,1,2,3]
    n=len(ids)
    prime=65521
    def P(ls):
        return nmod_poly(ls,prime)
    mod=P(entry["mod"])
    assert len(ss)==17 and ss[:2]==[1,0] and len(rr)==13 and q0*rr[0]
    assert mod.degree()==size and mod[size]==1
    z=P([0,1])
    vec=[P(entry["a"]),P([q0]) if special else P(entry["b"]),P(entry["c"]),z]
    def unit(g):
        return g.gcd(mod).degree()==0
    assert unit(mod.derivative()) and all(unit(y) for y in vec)
    pt=dict(enumerate(ss[2:]+rr,4))
    def ev(f):
        out=P([])
        for m,co in f.subs(pt).to_dict().items():
            term=P([int(co.p)*pow(int(co.q),-1,prime)%prime])
            for i,k in enumerate(m[:4]):
                term=term*vec[i].pow_mod(int(k),mod)%mod
            out+=term
        return out
    def det(M):
        out=P([])
        for perm in permutations(range(n)):
            term=P([1])
            for i,k in enumerate(perm):
                term=term*M[i][k]%mod
            out+=(-1)**sum(i<k and perm[i]>perm[k] for i in range(n) for k in range(n))*term
        return out
    def inv(g):
        d,u,_=g.xgcd(mod)
        assert d.degree()==0
        return u*pow(int(d[0]),-1,prime)%mod
    fs=system(special)
    assert not any(ev(f) for f in fs)
    mat=[[ev(f.derivative(k)) for k in ids] for f in fs]
    assert unit(det(mat))
    if special:
        H=h[17]
        assert unit(ev(h[12])) and unit(ev(h[5]-j+p*q-q*h[2]))
    else:
        H=h[17]+(h[3]-b)*h[14]
        assert unit(ev(b-q)) and unit(ev(h[14]))
        # Perturb R8,R5 in direction (1, q-3*b_old), b_old=(q-B)/4.
        tangent=[ev(f.derivative(26)+(q+3*b)*f.derivative(29)/4) for f in fs]
        assert unit(det([[tangent[i] if k==1 else mat[i][k] for k in range(n)] for i in range(n)]))
    assert H.derivative(31)==-v**2/2
    value=ev(2*H+v**2*R[12])*inv(z*z)%mod
    def independent(g):
        cur=P([1])
        M=[]
        for _ in range(size):
            M.append([int(cur[k]) for k in range(size)])
            cur=cur*g%mod
        return nmod_mat(M,prime).rank()==size
    assert independent(value)
    assert special or independent(vec[1])
    print(size,"distinct heights. Simple, all guards and transverse slopes verified.")


if __name__=="__main__":
    data=json.loads(Path(__file__).with_name("a-ten-lines.json").read_text())
    cert(False,data)
    cert(True,data)
