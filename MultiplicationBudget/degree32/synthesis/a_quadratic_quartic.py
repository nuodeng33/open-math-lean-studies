"""A quadratic chart with a dominant quartic shift. Rational identities only."""
from functools import lru_cache
from math import comb
import sympy as sy
from a_uniform_axis import E,V,v,eps,U,W,L,G,delta,r,q,J,o,zz,sub

S=v[20]
phys={j:23-j for j in range(7,22)}
phys.update({j:34-j for j in range(22,34)})
phys[40]=5
rows=[sub(pp,{3:o,6:o,5:(S-q)/4,18:J+3*S*v[21]/4,
              **{j:r*v[j] for j in range(22,34)}}) for pp in E[:7]]
m=2*(G-1)-delta
c=2*G*(G+1)-delta*(G-4)/2
num=m*rows[5]-c*((v[21]-4)*rows[2]-q*rows[1])
assert not num.subs({0:0})
F5=num//eps
x=sy.Symbol("x")


def head(pp,divided=False):
    base={35:0,**{j:0 for j in (*range(7,20),*range(21,34))}}
    return V.from_dict({mm:c0 for mm,c0 in pp.subs(base).to_dict().items()
                        if mm[2]+mm[34]+mm[38]+mm[40]+mm[20]==1
                        and mm[0]==(0 if divided else mm[20])})


def rank():
    combo=G*rows[3]+2*rows[4]+rows[5]
    assert [pp.degrees()[4] for pp in [*rows,combo,F5]]==[0,1,1,1,2,2,2,1,2]
    for i,pp in enumerate([*rows,combo,F5]):
        if i==1:continue
        if pp!=F5:assert not pp.subs({0:0,2:0,34:0,38:0,40:0})
        assert not pp.subs({2:0,34:0,38:0,40:0,**{j:0 for j in range(8,21,2)}})
    cut={1:0,2:0}
    assert head(rows[0]).subs(cut)==eps*S+r+3*q-J
    assert head(rows[3]).subs(cut).derivative(4)==-eps*S-r-6*q+2*J
    assert head(combo).subs(cut).derivative(4)==-9*eps*S-2*r-20*q+4*J
    assert head(F5,True).subs(cut).derivative(4).derivative(4).derivative(20)==24
    assert sub(head(F5,True).subs({2:0,34:0,38:0,40:0}),{1:-4*o/3,4:-o/2})==25*S/9
    y,z,h,w0,r0=sy.symbols("y z h w0 r0")
    def evaluate(pp):
        return sum(sy.Rational(str(cc))*x**mm[4]*(2/(x-1))**mm[1]*z**mm[20]*y**mm[38]*
                   h**mm[40]*w0**mm[2]*r0**mm[34] for mm,cc in head(pp).to_dict().items())
    w0=sy.solve(evaluate(rows[2]),w0)[0]
    r0=sy.solve(evaluate(rows[0]),r0)[0]
    assert not sy.cancel(evaluate(rows[0])) and not sy.cancel(evaluate(rows[2]))
    mat=sy.Matrix([sy.cancel(evaluate(pp)*(x-1)**4) for pp in rows[3:]]).jacobian([y,h,z])
    assert sy.expand(mat[:3,:].det()-4*x**4*(x-1)**7*(2*x+1)*(3*x**3-9*x**2-x-1))==0
    assert sy.expand(mat[[0,1,3],:].det()-4*x**4*(x-1)**6*(2*x+1)*
                     (15*x**4-26*x**3-18*x**2-2*x-1))==0
    assert mat[2,0]==mat[2,1]==0 and mat[2,2].subs(x,-sy.S(1)/2)
    assert sy.cancel(evaluate(rows[3]).subs({x:-sy.S(1)/2,z:0})-(y-3*h)/6)==0
    print("Polar system, two rank minors and the exceptional 25/9 verified.")


def normal(xx):
    # In Laurent calculations slot 0 holds x=1-eps and slot 3 holds 1/x.
    out={}
    for mm,c0 in xx.to_dict().items():
        h=min(mm[3],mm[0])
        ind=(mm[0]-h,*mm[1:3],mm[3]-h,*mm[4:])
        out[ind]=out.get(ind,0)+c0
    return V.from_dict(out)


def solve(src,wt,N,initial,inv=None,pole=6):
    ids=tuple(initial)
    laurent=inv is None
    norm=normal if laurent else lambda xx:xx
    if laurent:
        args={**initial,**{j:zz for j in wt}}
        def entry(pp,j):
            vv=sub(pp.derivative(j),args)
            assert not any(any(mm[1:]) for mm in vv.monoms())
            return sum(sy.Rational(str(c0))*x**mm[0] for mm,c0 in vv.to_dict().items())
        mat=sy.Matrix([[entry(pp,j) for j in ids] for pp in src[:len(ids)]])
        assert sy.expand(mat.det())=={3:4*x**4,4:-4*x**pole}[len(ids)]
        def pol(pp):
            return sum((int(cc.p)*L**6*eps**int(mm[0])/int(cc.q)
                        for mm,cc in sy.Poly(sy.cancel(x**6*pp),x).terms()),zz)
        inv=[[pol(kk) for kk in row] for row in mat.inv().tolist()]
    terms=[]
    for pp in src:
        dd={}
        for mm,c0 in pp.to_dict().items():
            d=sum(mm[j]*k for j,k in wt.items())
            if d>N:continue
            key=tuple(mm[j] for j in ids),d
            xx=tuple(0 if j in ids else n for j,n in enumerate(mm))
            dd.setdefault(key,{})[xx]=c0
        terms.append([(k,d,V.from_dict(dic)) for (k,d),dic in dd.items()])
    vals=[[vv]+[zz]*N for vv in initial.values()]
    @lru_cache(None)
    def power(mm,j):
        if not any(mm):return zz if j else o
        ii=next(ii for ii,nn in enumerate(mm) if nn)
        ll=tuple(nn-int(ii==k) for k,nn in enumerate(mm))
        return sum((vals[ii][k]*power(ll,j-k) for k in range(j+1)),zz)
    def coef(i,j):
        return norm(sum((pp*power(mm,j-d) for mm,d,pp in terms[i] if d<=j),zz))
    assert not any(coef(i,0) for i in range(len(src)))
    out=[[zz] for pp in src]
    for j in range(1,N+1):
        rhs=[coef(ii,j) for ii in range(len(ids))]
        for ii in range(len(ids)):
            vals[ii][j]=-norm(sum((a*b0 for a,b0 in zip(inv[ii],rhs)),zz))
        power.cache_clear()
        for i in range(len(src)):
            out[i].append(coef(i,j))
            assert i>=len(ids) or not out[i][-1],(i,j,out[i][-1])
    return vals,out,inv


def at(poly,dd=0,diagonal=False):
    out={}
    for mm,c0 in poly.to_dict().items():
        d=dd-(sum(mm[j]*k for j,k in phys.items()) if diagonal else 0)
        if d<0:continue
        i=mm[0]-mm[3]
        key=(0,0,0,0,*mm[4:])
        out[key]=out.get(key,0)+((-1)**d*comb(i,d) if i>=0 else comb(-i+d-1,d))*c0
    return V.from_dict(out)



def thin():
    p=v[21]-4
    src=[*rows,F5]
    for pp in src:
        assert not sub(pp,{0:zz,35:zz,4:zz,1:p/2,2:q/2,34:J+p*q/4})
    wt={**phys,38:3,4:4,35:4}
    initial={1:-o-eps,2:zz,34:zz}
    vals,res,_=solve([sub(pp,{0:o-eps}) for pp in src],wt,9,initial)
    change=G-eps*(1-eps)*(4*v[19]-v[21]**2)/8
    def jet(i,j):
        return normal(sub(res[i][j],{4:change}))
    assert vals[2][3]==-eps*q and at(vals[2][5]).subs({38:0})==J
    for i in range(3,8):
        assert not any(jet(i,j) for j in range(7))
        assert all(not jet(i,j).subs({4:0,35:0}) for j in range(9))
    piv=at(jet(3,9).subs({4:0,35:0}),1)
    assert piv.derivative(14)==-1 and not piv.derivative(38)
    assert not any(piv.derivative(j) for j in range(22,34))
    for i in (4,5,6):
        assert not at(jet(i,9).subs({4:0,35:0}),1)
    assert [at(jet(i,7)) for i in (3,4,6,7)]==[
        -G*q-2*delta*q,-G*q+11*delta*q/4,4*delta*q,
        -4*G*S+8*G*q-4*S*delta+16*delta*q]
    assert [at(jet(i,9)).subs({38:0}) for i in (3,4,6)]==[
        G*J,G*J+delta*J/4,-4*delta*J]
    assert [at(jet(i,7),1).subs({38:0}) for i in (3,4,6)]==[
        -S*delta/4,-G*S+5*S*delta/4,-2*G*S]
    print("Center correction, orders through nine, S7 pivot and all first variations checked.")
    return piv


def chart(high):
    out=[]
    for i,pp in enumerate(rows):
        dic={}
        for mm,cc in pp.to_dict().items():
            if mm[35]:continue
            k=sum(mm[j]*val for j,val in phys.items())
            h=mm[38]+mm[2]+mm[34]-int(i!=1)
            assert k+3*h>=0
            if (k+mm[0]>12 if high else k+h>10):continue
            key=(mm[0]+(k if high else 0),*mm[1:38],k+h,*mm[39:])
            dic[key]=dic.get(key,0)+cc
        out.append(V.from_dict(dic) if high else sub(V.from_dict(dic),{0:o-eps}))
    return out


def wide(piv):
    # Match coefficients for q=d^3, rho=d*s via the stretches s=d^2*t and t=eps*z.
    initial={1:-o-eps,2:(3*eps-o)/4,34:-eps,4:zz}
    _,low,inv=solve(chart(False),{38:1},10,initial)
    assert not any(low[4][:8])
    assert not any(low[5][j]+2*low[6][j]+3*(o-eps)*q**2*low[4][j-2]/8
                   for j in range(2,10))
    assert not any(low[i][j] for i in (5,6) for j in (0,1))
    inv0=[[kk.subs({0:1,3:1}) for kk in row] for row in inv]
    initial0={1:-2*o,2:o/2,34:-o,4:zz}
    _,high,_=solve(chart(True),{0:1},12,initial0,inv0)
    assert not any(high[4][:10])
    assert not any(high[5][j]+2*high[6][j]+3*eps*q**2*high[4][j-1]/8 for j in range(1,12))
    aa=high[4][10]
    bb=high[5][12]+2*high[6][12]+3*eps*q**2*high[4][11]/8
    assert aa==eps**10*at(low[4][8],10,True)
    bc=V.from_dict({mm:c0 for mm,c0 in bb.to_dict().items() if mm[38]==10})
    assert bc==eps**12*at(low[5][10]+2*low[6][10]+3*(o-eps)*q**2*low[4][8]/8,12,True)
    assert len(aa)==115 and len(bc)==181
    assert aa.subs({j:0 for j in phys})==715*eps**10*q**8/32768
    assert aa.derivative(14)==eps**10*q**8 and bc.derivative(13)==-5*eps**12*q**10
    assert not any(aa.derivative(j) for j in range(7,14))
    top=V.from_dict({mm:c0 for mm,c0 in aa.to_dict().items()
                     if sum(mm[j]*k for j,k in phys.items())==9})
    assert top==-piv*eps**10*q**8
    print("Two Laurent stretches agree. Orders 10 and 12, 115 and 181 terms, S6 slope -5.")


if __name__=='__main__':
    rank()
    wide(thin())
