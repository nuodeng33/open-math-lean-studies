"""Dominant linear coefficient, quartic shift larger than K and K^(3/2).
All series operations take place over QQ, using no sampled target values.
"""
from functools import lru_cache, reduce
from itertools import combinations
import sympy as sy
from a_uniform_axis import E,V,v,eps,U,W,L,G,p,delta,r,o,zz,sub

ids=(1,2,34,4)


def lc(i):
    return sub(E[i],{3:o,5:o,6:(v[21]-p)/4,**{jj:r*v[jj] for jj in range(22,34)}})


Ge=[lc(i) for i in range(8)]
m=2*(G-1)-delta
n=2*G*(G+1)-delta*(G-4)/2
f5num=m*Ge[5]-n*(p*Ge[2]-(v[20]-4)*Ge[1])
assert not f5num.subs({0:0})
F5=f5num//eps
Ee=[*Ge[:3],F5,Ge[3],Ge[4],Ge[6],Ge[7]]


def first():
    P,H,D,X=sy.symbols("P H D X")
    gg=1+2/X
    Us=X*(-P-D*(X**2-6))/4
    tt=-3*P-3*H/4
    rs=tt+4*D-2*Us*X
    def get1(pp):
        val=sub(pp,{18:3*(v[21]*v[20]-v[18])/4})
        weight=lambda mm:mm[0]+mm[1]+mm[18]+mm[34]+mm[37]
        assert all(weight(mm)>=1 for mm in val.monoms())
        vv=V.from_dict({mm:c for mm,c in val.to_dict().items() if weight(mm)==1 and
                       not sum(mm[jj] for jj in (*range(7,18),*range(19,34),35))})
        return sy.factor(sum(sy.Rational(str(cc))*D**mm[0]*Us**mm[1]*X**mm[2]*
                             gg**mm[4]*rs**mm[34]*P**mm[37]*H**mm[18]
                             for mm,cc in vv.to_dict().items()))
    assert not get1(Ge[1]) and not get1(Ge[0])
    vec=sy.Matrix([sy.cancel(get1(Ge[ii])*X**(1 if ii==3 else 2)) for ii in [3,4,5,7]])
    mat=vec.jacobian([P,H,D])
    dets=[mat[list(idx),:].det().expand() for idx in combinations(range(4),3)]
    assert sy.Poly(reduce(sy.gcd,dets),X).monic()==sy.Poly(X**2*(X+2)**4*(3*X+4)/3,X,domain=sy.QQ)
    assert F5.degrees()[4]==2
    cut={0:0,1:0,34:0,35:0,37:0,**{j:0 for j in range(7,34)}}
    assert F5.derivative(4).derivative(4).subs({**cut,2:0})==96
    f=F5.subs(cut)
    value=sum(sy.Rational(str(cc))*X**mm[2]*gg**mm[4] for mm,cc in f.to_dict().items())
    assert not sy.cancel(value+16*(X+2)*(2*X**3+5*X**2-6)/X**2)
    print("G pole excluded, maximal minors and fifth-row factors verified.")


def jet0():
    q=v[20]-4
    T=v[18]+3*(p*q-v[21]*v[20])/4
    for pp in Ee:
        assert not sub(pp,{0:zz,35:zz,4:zz,1:p/2,2:q/2,34:T-p*q/2})
    off={0:0,1:0,34:0,37:0,**{j:0 for j in range(7,34)}}
    for j in (0,1,4,5,7):
        assert not Ee[j].subs(off)
    for j in (0,1,4,5,7):
        assert not sub(Ee[j],{0:zz,1:zz,34:zz,37:zz,18:3*v[20]*v[21]/4})
    print("Exact divisibilities on both coordinate planes verified.")

X=sy.Symbol("X")
def plane(smode):
    # At delta=0, solve first around p=0 or around epsilon=0.
    # In the latter case invert p and replace F5 by E4.
    if smode==0:
        change={1:U-eps,2:W-2}
        free=eps
        order=[0,1,2,3,4,5,7]
    else:
        change={1:U+p/2,2:W-2,34:r-p}
        free=p
        order=[0,1,2,5,4,3,7]
    terms=[]
    for i in order:
        pp=sub(Ee[i],change)
        dd={}
        for mm,c0 in pp.to_dict().items():
            if mm[35]:continue
            kk=(mm[0] if smode else mm[37])+sum(mm[jj]*(23-jj) for jj in range(7,22))+sum(mm[jj]*(34-jj) for jj in range(22,34))
            if kk>10:continue
            key=(tuple(mm[jj] for jj in ids),kk)
            xx=tuple(0 if j in ids else n for j,n in enumerate(mm))
            dd.setdefault(key,{})[xx]=dd.setdefault(key,{}).get(xx,0)+c0
        terms.append([(k,j0,V.from_dict(val)) for (k,j0),val in dd.items()])
    def ent(grp,i):
        return sum(sy.Rational(str(c))*X**(m[37] if smode else m[0]) for ex0,d,pp in grp if d==0 and sum(ex0)==1 and ex0[i]==1 for m,c in pp.to_dict().items())
    J0=sy.Matrix([[ent(g,j) for j in range(4)] for g in terms[:4]])
    assert J0.det()==(-4*X if smode else -64)
    if smode:
        vv=sub(Ee[3],change)
        der=[]
        for jj in ids:
            pp=vv.derivative(jj).subs({0:0,1:0,2:0,4:0,34:0,35:0,**{ii:0 for ii in range(7,34)}})
            der.append(sum(sy.Rational(str(c))*X**m[37] for m,c in pp.to_dict().items()))
        original=J0.copy()
        original[3,:]=sy.Matrix([der])
        assert original.det()==2*(X**3-32)
    inv=J0.inv()
    def norm(xx):
        # Slot L stands for p^{-1} on the second chart.
        if not smode:return xx
        out={}
        for mm,c0 in xx.to_dict().items():
            h=min(mm[3],mm[37])
            ind=mm[:3]+(mm[3]-h,)+mm[4:37]+(mm[37]-h,)+mm[38:]
            out[ind]=out.get(ind,0)+c0
        return V.from_dict(out)
    def pol(pp):
        return norm(sum((int(c0.p)*L**6*free**int(xx[0])/int(c0.q) if smode else int(c0.p)*free**int(xx[0])/int(c0.q) for xx,c0 in sy.Poly(sy.cancel(pp*(X**6 if smode else 1)),X).terms()),zz))
    mat=[[pol(inv[i,j]) for j in range(4)] for i in range(4)]
    N=10 if smode else 9
    vals=[[zz]*(N+1) for j in range(4)]
    @lru_cache(None)
    def power(mm,j):
        if not any(mm):return zz if j else o
        ii=next(ii for ii,nn in enumerate(mm) if nn)
        ll=tuple(nn-int(ii==k) for k,nn in enumerate(mm))
        return sum((vals[ii][k]*power(ll,j-k) for k in range(j+1)),zz)
    def coef(i,j):
        return norm(sum((pp*power(mm,j-d) for mm,d,pp in terms[i] if d<=j),zz))
    assert not any(coef(ii,0) for ii in range(len(terms)))
    for j in range(1,N+1):
        pp=[coef(ii,j) for ii in range(4)]
        for i in range(4):vals[i][j]=-norm(sum((aa*bb for aa,bb in zip(mat[i],pp)),zz))
        power.cache_clear()
        for i in range(len(terms)):
            if not (j==N and i==4):
                assert not coef(i,j),(i,j)
    return coef(4,N)


def tangent():
    # Recover the coefficient of delta, with epsilon and p weight five.
    X,Y,Z=v[18],v[20],v[21]
    h=X-3*Y*Z/4
    terms=[]
    for vv in Ee:
        dd={}
        for mm,c0 in vv.to_dict().items():
            d0=5*mm[0]+mm[35]+5*mm[37]+sum(mm[j]*(23-j) for j in range(7,22))+sum(mm[j]*(34-j) for j in range(22,34))
            if d0>6:continue
            key=tuple(mm[j] for j in ids),d0
            xx=tuple(0 if j in ids else n for j,n in enumerate(mm))
            dd.setdefault(key,{})[xx]=dd.setdefault(key,{}).get(xx,0)+c0
        terms.append([(k,d0,V.from_dict(dic)) for (k,d0),dic in dd.items()])
    vals=[[vv]+[zz]*6 for vv in (zz,-2*o,zz,zz)]

    @lru_cache(None)
    def power(mm,j):
        if not any(mm):return zz if j else o
        ii=next(ii for ii,nn in enumerate(mm) if nn)
        ll=tuple(nn-int(ii==k) for k,nn in enumerate(mm))
        return sum((vals[ii][k]*power(ll,j-k) for k in range(j+1)),zz)
    def coef(i,j):
        return sum((pp*power(mm,j-d) for mm,d,pp in terms[i] if d<=j),zz)
    for j in range(1,7):
        y,x,z,h0=[coef(ii,j) for ii in range(4)]
        vals[0][j]=x/2
        vals[2][j]=2*x-y
        vals[3][j]=h0/16
        vals[1][j]=z/2-h0/8
        power.cache_clear()
        assert not any(coef(ii,j) for ii in range(4))
        if j<6:assert not any(coef(ii,j) for ii in [4,5,7])
    assert not any(vals[2][:5]) and vals[2][5]==h-p
    assert coef(4,6)==delta*(eps-p-h)
    assert coef(5,6)==delta*(-9*eps-3*h/4+15*p/4)
    assert coef(7,6)==delta*(-8*eps-4*h+4*p)
    print("Coefficient of delta and three independent label combinations checked.")


def compare():
    C=plane(False)
    assert C==plane(True)
    assert len(C.to_dict())==115
    assert all(mm[0]==1+mm[37] and not mm[3] for mm in C.monoms())
    assert C.derivative(14)==-eps
    assert V.from_dict({mm:c0 for mm,c0 in C.to_dict().items() if mm[37]==9})==-715*eps**10*p**9/32768
    print("Two expansions agree on all 115 terms. End coefficients checked.")


if __name__=="__main__":
    first()
    jet0()
    tangent()
    compare()
