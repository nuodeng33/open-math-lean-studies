"""Geometric degree 130 on the A half-difference degree-nine boundary."""
import json
from pathlib import Path
from itertools import permutations
from flint import fmpq_mpoly_ctx,nmod_poly,nmod_mat

ctx=fmpq_mpoly_ctx.get(("a","b","v","t"))
a,b,v,t=ctx.gens()

def series(S,R):
 h=[ctx.constant(1)]
 for i in range(1,14):
  q=h[0]*S[i]+2*b*S[i-1]+(a*S[i-2] if i>=2 else 0)-(v*R[i-3] if i>=3 else 0)
  h.append((q-sum(h[j]*h[i-j] for j in range(1,i)))/2)
 return h

def check():
    data=json.loads(Path(__file__).with_name("a-nine-height.json").read_text())
    S,R=data["S"],data["R"]
    assert S[:2]==[1,0] and R[0] and len(S)==17 and len(R)==13
    p=65521
    def P(ls):
        return nmod_poly(ls,p)
    mod=P(data["mod"])
    assert mod.degree()==130 and mod[130]==1
    z=P([0,1])
    vec=[P(data["a"]),P(data["b"]),z]
    def unit(q):
        return q.gcd(mod).degree()==0
    assert unit(mod.derivative()) and all(unit(q) for q in vec)
    def ev(f):
        out=P([])
        for m,co in f.to_dict().items():
            term=P([int(co.p)*pow(int(co.q),-1,p)%p])
            assert not m[3]
            for i,n in enumerate(m[:3]):
                term=term*vec[i].pow_mod(int(n),mod)%mod
            out+=term
        return out
    H=series(S,R)
    assert all(not ev(f) for f in H[10:13])
    def det(M):
        out=P([])
        for perm in permutations(range(3)):
            term=P([1])
            for i,j in enumerate(perm):
                term=term*M[i][j]%mod
            out+=(-1)**sum(i<j and perm[i]>perm[j] for i in range(3) for j in range(3))*term
        return out
    def inv(q):
        c,u,_=q.xgcd(mod)
        assert c.degree()==0
        return u*pow(int(c[0]),-1,p)%mod
    jac=[[ev(f.derivative(j)) for j in range(3)] for f in H[10:13]]
    dj=det(jac)
    assert unit(dj)
    # Read R5 from the coefficient of degree 13 at R5=0.
    Q=2*H[13]+v*R[10]
    value=ev(Q)*inv(z)%mod
    h=P([1])
    M=[]
    for _ in range(130):
        M.append([int(h[j]) for j in range(130)])
        h=h*value%mod
    assert nmod_mat(M,p).rank()==130
    zero=P([])
    dH=[zero,zero,z*pow(2,-1,p)]
    vel=[]
    for j in range(3):
        vel.append(det([[dH[k] if i==j else jac[k][i] for i in range(3)] for k in range(3)])*inv(dj)%mod)
    # At fixed a,b,v, d(2H13)/dR6 = b*v.
    deriv=(vec[1]*z+sum((ev(Q.derivative(j))*vel[j] for j in range(3)),zero)-value*vel[2])*inv(z)%mod
    assert unit(deriv+2*vec[1])
    print("130 simple high points, 130 distinct R5 values and transverse R3 slopes.")
    assert 46+28*3==130 and 6*130+6*9*10==10*11*12


def identify():
    from a_linear_endpoint import endpoint
    from a_shift_high import ctx,l,zero,one
    P,Q,D,B,_=endpoint(True)
    sig=ctx.gen(34)
    vs=ctx.gens()
    h=[one]
    aa=vs[6]
    S=vs[21]
    a0=l**2+S-4*aa
    def S0(k):return vs[23-k] if k>=2 else (one if k==0 else zero)
    def R0(k):return sig*(one if k==0 else vs[34-k]) if k>=0 else zero
    for j in range(1,14):
        h.append((S0(j)+2*l*S0(j-1)+a0*S0(j-2)-R0(j-3)
                  -sum(h[k]*h[j-k] for k in range(1,j)))/2)
    assert P==-4*h[10]
    assert Q==2*h[11]+2*l*h[10]
    assert D==4*h[12]-4*l*h[11]+(-8*l**2-24*aa+8*S)*h[10]
    assert B==4*h[13]+12*l*h[12]+(-28*l**2+20*aa-4*S)*h[11]+(-36*l**3+20*l*aa-4*l*S)*h[10]
    print("Full triangular identification with the earlier 46-sheet curve.")


def ninth():
    import sympy as sy
    t,f,h,r,p,q,u,v,w,k,alpha=sy.symbols('t f h r p q u v w k alpha')
    d=alpha*t
    aa=p-alpha
    bb=q-f/t
    g=k-aa*alpha-r/t
    n=u+aa*r+bb*f+g*d
    m=v+aa*h+bb*r+g*f
    l=w+bb*u+aa*v+g*h
    X,Y=alpha-aa,f/t-bb
    E=l-Y*n-X*m
    P8=2*n*m
    P6=X*P8+n*E
    P5=Y*P8+m*E
    P3=h/t*P8-bb*P6-aa*P5+E*l
    def ck(y,k,target):
        assert sy.Poly(sy.expand(t**k*y),t).nth(0)==target
    for expr,power,want in [(n,1,-f**2),(m,1,-2*f*r),(E,2,2*f**3),
            (P8,2,4*f**3*r),(P6,3,-2*f**5),(P5,3,4*f**4*r),(P3,4,-2*f**6)]:
        ck(expr,power,want)
    print("Degree nine: transverse readout columns verified.")


if __name__=="__main__":
    check()
    identify()
    ninth()
