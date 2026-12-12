"""Classification and regular part of the monomial line for dominant b."""
from functools import lru_cache, reduce
from itertools import combinations

import sympy as sp

from a_joint_certificate import amplitude, heads
from a_shift_high import ee, twin, ctx, K, u, w, l, g, b, one, zero, S, R


def classify():
    variables=sp.symbols("x u w l g b a S0:15 R3:16")
    _,U,W,L,G,*_=variables
    r=variables[34]
    def convert(pp):
        return sum(sp.Rational(str(c))*sp.prod(a0**e for a0,e in zip(variables,m) if e)
                   for m,c in pp.subs({5:1,6:0,0:1}).to_dict().items())
    E=list(map(convert,heads))
    assert [sp.expand(pp.subs({U:-1,W:-2*L,r:0,G:0})) for pp in E]==[0]*8
    def check(lhs,rhs):
        assert sp.cancel(lhs-rhs)==0
    sub={L:0}
    check(E[0].subs(sub),2*U*W)
    check(E[1].subs(sub),2*U*G+W**2)
    sub[W]=0
    sub[G]=0
    check(E[2].subs(sub),3*U**2-U*r+4*U+1)
    check(E[6].subs(sub),2*U**3+2*U**2*r-4*U**2-3*U*r**2/2+12*U*r-14*U+r**3/4-3*r**2+10*r-8)
    check(E[6].subs(sub).subs(r,3*U+4+1/U),(U+1)**4*(5*U**2-4*U+1)/(4*U**3))
    opened=[pp.subs(W,W*L).subs(G,G*L**2) for pp in E]
    check(opened[0],L*(2*U*W+r-4))
    check(opened[1],L**2*(2*U*(G-1)+W**2-6))
    check(opened[3].subs({U:0,r:4}),L**2*(12*W+28))
    opened=[pp.subs(r,4-2*U*W).subs(G,1+(6-W**2)/(2*U)) for pp in opened]
    check(opened[3],L**2*(W+2)*(6*U-W**2+2*W+14))
    for change,var,want in [({W:-2},U,U*(U+1)**2),({U:(W**2-2*W-14)/6},W,(W+2)**4*(W**2-2*W-14))]:
        mat=[]
        for index in (2,4,5,6,7):
            reduced=opened[index]/(1 if index in (2,6) else L)
            nn,dd=sp.fraction(sp.cancel(reduced.subs(change)))
            assert not dd.has(L)
            nn=nn.expand()
            a0,b0=nn.coeff(L,3),nn.coeff(L,0)
            check(nn,a0*L**3+b0)
            mat.append((a0,b0))
        minors=[(aa*dd-bb*cc).expand() for (aa,bb),(cc,dd) in combinations(mat,2)]
        assert sp.Poly(reduce(sp.gcd,minors),var).monic()==sp.Poly(want,var,domain=sp.QQ)
    print("Line and quadratic, exact minor gcds on both charts.")


def regrade(pp,deg):
    # Divide by the amplitude K and keep the excess power as a variable.
    raw={}
    for mm,val in pp.to_dict().items():
        j=amplitude(mm)-deg
        assert j>=0
        key=(j,*mm[1:])
        assert key not in raw
        raw[key]=val
    return ctx.from_dict(raw).subs({5:1})


G1=[regrade(pp,dd) for pp,dd in zip(ee+[twin],[2,3,3,3,5,5,5,5])]
indices=[1,2,4,6,0]
limit=9


def norm(pp):
    # Use the vacated w slot for 1/l.
    dd={}
    for mm,c in pp.to_dict().items():
        h=min(mm[3],mm[2])
        jj=mm[:2]+(mm[2]-h,mm[3]-h)+mm[4:]
        dd[jj]=dd.get(jj,0)+c
    return ctx.from_dict(dd)


def terms(vv):
    out={}
    for mm,c in vv.to_dict().items():
        deg=sum((23-j)*mm[j] for j in range(7,22))+sum((35-j)*mm[j] for j in range(22,35))
        if deg>limit:
            continue
        key=tuple([deg]+[mm[j] for j in indices])
        yy=(0,0,0,mm[3],0,0,0)+mm[7:34]+(sum(mm[22:]),)
        out.setdefault(key,{})[yy]=out.setdefault(key,{}).get(yy,0)+c
    return [(key,ctx.from_dict(dd)) for key,dd in out.items()]


def inverse():
    args=[zero,-one,-2*l,l,zero,zero,zero]+[zero]*28
    X=sp.Symbol("L")
    def entry(pp):
        vv=pp.compose(*args)
        return sum(sp.Rational(str(c))*X**m[3] for m,c in vv.to_dict().items())
    mat=sp.Matrix([[entry(pp.derivative(jj)) for jj in indices] for pp in G1[:5]])
    assert mat.det().expand()==64*X**8
    def cast(pp):
        coeffs=sp.Poly(sp.cancel(pp*X**8),X).terms()
        return norm(w**8*sum((int(cc.p)*l**int(kk[0])/int(cc.q) for kk,cc in coeffs),zero))
    inv=mat.inv()
    return [[cast(inv[ii,jj]) for jj in range(5)] for ii in range(5)]

def series():
    eq=[terms(v0) for v0 in G1]
    M=inverse()
    slots=[[head]+[zero]*limit for head in (-one,-2*l,zero,zero,zero)]

    @lru_cache(None)
    def power(ex,d):
        if not any(ex):
            return zero if d else one
        j=next(j for j,h in enumerate(ex) if h)
        prev=tuple(h-int(i==j) for i,h in enumerate(ex))
        return sum((slots[j][k]*power(prev,d-k) for k in range(d+1)),zero)

    def term(ii,d):
        return norm(sum((pp*power(key[1:],d-key[0]) for key,pp in eq[ii] if key[0]<=d),zero))
    assert not any(term(i,0) for i in range(8))
    for d0 in range(1,limit+1):
        bb=[term(i,d0) for i in range(5)]
        for j in range(5):
            slots[j][d0]=-norm(sum((aa*cc for aa,cc in zip(bb,M[j])),zero))
        power.cache_clear()
        assert not any(term(i,d0) for i in range(5))
        if d0<limit:
            assert not slots[4][d0] and not any(term(ii,d0) for ii in (5,6,7))
    C=slots[4][9]
    assert [term(ii,9) for ii in (5,6,7)]==[norm(a0*C) for a0 in (-18*l**2,-4*l,-26*l**2)]
    assert len(C.to_dict())==115
    assert ctx.from_dict({mm:c for mm,c in C.to_dict().items() if mm[34]==9})==-715*w**16*R[15]**9/32768
    A0=(-S[7]+(S[9]*S[14]+S[10]*S[13]+S[11]*S[12])/2
        -3*S[11]*S[14]**2/8-3*S[12]*S[13]*S[14]/4-S[13]**3/8+5*S[13]*S[14]**3/16)
    assert C.subs({34:0})==-l**2*A0
    assert C.derivative(14)==l**2
    print("Jacobian 64*L^8. All degrees through nine checked in all eight rows.")


if __name__=="__main__":
    classify()
    series()
