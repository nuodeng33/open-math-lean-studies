"""Exact certificates for high-parameter and low-coordinate projections of C walls."""
from c_wall_sextics import *
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from flint import nmod_poly as Poly

pr=65521


def plain(f):
    return ctx.from_dict({(*m[:3],m[3]-m[4],*m[4:]):cc for m,cc in f.to_dict().items()})


def family(i):
    if i==4:
        return list(map(plain,[2*chi-A*B,r11,q5*r10-q6*r9,j7,jred,qs[1]]))
    return [plain(z0) for z0 in [r11,[r10,r9][i],j7,ps0[i],jred]]


def replay_one(entry,wall,fixed,n):
    modulus=Poly(entry["modulus"],pr)
    pars={int(j):k0 for j,k0 in entry["fixed"].items()}
    coords=entry["indices"]
    assert modulus.degree()==n and modulus[n]==1
    assert modulus.gcd(modulus.derivative()).degree()==0
    ids=[k0 for k0 in range(6) if k0!=fixed]
    assert sorted(coords)==ids and len(entry["polys"])==len(ids)-1
    assert set(pars)==set(range(37))-set(ids)
    vs=[Poly(q,pr) for q in entry["polys"]]+[Poly([0,1],pr)]
    @lru_cache(None)
    def mon(mm):
        if not any(mm):
            return Poly([1],pr)
        j=next(k for k,i in enumerate(mm) if i)
        return vs[j]*mon((*mm[:j],mm[j]-1,*mm[j+1:]))%modulus
    def ev(f):
        z0=Poly([],pr)
        for mm,k in f.subs(pars).to_dict().items():
            co=int(k.p)*pow(int(k.q),-1,pr)%pr
            z0+=mon(tuple(int(mm[j]) for j in coords))*co
        return z0
    def is_unit(q):
        return q.gcd(modulus).degree()==0

    eqs=family(wall)
    assert not any(ev(f) for f in eqs)
    for f in [p,h,q5,q6,t6,t5,theta]:
        assert is_unit(ev(plain(f)))

    for f in [A-T/4,B-Y/4,D,U-D*T/8,Vr-D*Y/8,c]:
        assert is_unit(ev(f))
    if wall==4:
        # Invert the zero section, directly in the etale algebra.
        def inv(a):
            d0,a0,_=a.xgcd(modulus)
            assert d0.degree()==0
            return (a0*pow(int(d0[0]),-1,pr))%modulus
        def scale0(a,x):
            return [a*x0%modulus for x0 in x]
        def add0(x,y):
            return [(x[j] if j<len(x) else zero0)+(y[j] if j<len(y) else zero0)
                    for j in range(max(len(x),len(y)))]
        def mul0(x,y):
            ret=[zero0]*(len(x)+len(y)-1)
            for i,t0 in enumerate(x):
                for j,t1 in enumerate(y):
                    ret[i+j]=ret[i+j]+t0*t1%modulus
            return ret
        zero0=Poly([],pr)
        one0=Poly([1],pr)
        half=one0*pow(2,-1,pr)
        def mono(i,a):
            return [zero0]*i+[a]

        cin=[ev(plain(f)) for f in C[::-1]]
        target=[ev(plain(f)) for f in y[::-1]]
        traw=[ev(plain(f)) for f in tc[::-1]]
        amp=ev(plain(r10))*inv(ev(plain(q6)))%modulus
        assert is_unit(amp)
        traw[0]+=amp
        beta=ev(plain(rem1[26]))*inv(ev(plain(t6)))%modulus
        target[3]+=beta*ev(plain(t3))%modulus-ev(plain(rem1[29]))
        shape=add0(mono(4,one0),[zero0,cin[5]*half,cin[6]*half])
        # Check prefix and build the upper part of C(M^2 - 2e*w).
        assert (traw[7]-cin[3]-cin[6]*traw[9]-cin[5]*traw[10]+2*cin[6]*cin[5])%modulus==0
        w0=scale0(amp,cin)
        base=add0(mul0(cin,add0(mul0(traw,traw),scale0(-2*one0,mul0(shape,w0)))),scale0(beta,traw))
        err=add0(target,scale0(-one0,base))
        # Subtract freely available columns from high to low.
        cols0=[mul0(cin,cin),mul0(cin,[zero0,zero0]+shape),
               mul0(cin,[zero0]+shape),[zero0]*4+cin,[zero0]*3+cin,[zero0]*2+cin,
               [zero0]+cin,cin]
        for col in cols0:
            err=add0(err,scale0(-err[len(col)-1],col))
        assert all(not a0 for j,a0 in enumerate(err) if j not in (0,1,2,4))
        print("Verified the original quartic wall and its beta on all 1251 samples.")

    mat=[[ev(f.derivative(j)) for j in coords] for f in eqs]
    @lru_cache(None)
    def det(cols):
        if not cols:
            return Poly([1],pr)
        return sum(((-1)**j*mat[len(ids)-len(cols)][i]*det(cols[:j]+cols[j+1:])
                    for j,i in enumerate(cols)),Poly([],pr))%modulus
    assert is_unit(det(tuple(range(len(ids)))))
    print("mod",pr,"wall",4 if wall==4 else wall+1,"fixed",fixed,":",n,"simple points and guards verified.")


def samples():
    info=json.loads(Path(__file__).with_name("c-wall-pencils.json").read_text())
    for case,i,j,n in [('00',0,0,306),('01',0,1,407),('10',1,0,334),('11',1,1,352),('4',4,None,1251)]:
        replay_one(info[case],i,j,n)

def mixed(ss):
    from residue_upper import certified_hull
    sums={}
    mv=0
    for n in range(1,6):
        for ids in combinations(range(5),n):
            pts=ss[ids[0]] if n==1 else [tuple(x+y for x,y in zip(a,b))
                   for a in sums[ids[:-1]] for b in sums[ids[-1],]]
            sums[ids],vol=certified_hull(pts,True)
            mv+=(-1)**(5-n)*vol
    assert mv%120==0
    print("support sizes",list(map(len,ss)),"volume sum",mv,"mixed volume",mv//120)
    return mv//120


def four_system():
    args=list(ctx.gens())
    args[0]+=T/4
    args[1]+=Y/4
    args[3]+=D*T/8
    args[4]+=D*Y/8
    args[8]=T*Y/8-2*A*B
    high=q5*r10-q6*r9
    return [plain(f).compose(*args) for f in [r11,high,j7,jred,qs[1]-c**2*high]]


def upper():
    for i,j,n in [(0,0,306),(0,1,407),(1,0,334),(1,1,352)]:
        args=list(ctx.gens())
        args[1-j]+=(Y,T)[j]/4
        args[4-j]+=D*(Y,T)[j]/8
        rows=[f.compose(*args) for f in family(i)]
        if (i,j)==(1,0):
            rows[3]-=7*U*rows[0]/4+4*D*rows[1]
            rows[4]-=4*U**2*rows[0]/3+8*U*D*rows[1]/3
        ss=[sorted({tuple(int(m[k]) for k in range(6) if k!=j)
                    for m in f.monoms()}) for f in rows]
        assert mixed(ss)==n
    rows=four_system()
    ss=[sorted({(int(m[0]-m[1]),*map(int,m[2:6])) for m in f.monoms()}) for f in rows]
    assert mixed(ss)==1252
    boundary(rows)


def boundary(rows):
    # Centered A*B=L, D=1/t. Check all formal heads at general parameters,
    # and the transverse determinant at one rational specialization.
    a,b,u,v,k,t,y,L=sp.symbols("a b u v k t y L")
    top=[3,4,4,7,10]
    T0=sp.Symbol("T")
    center={b:-y/20, v:-y/8, u:y/(16*L), k:(y*T0-80*L)/(256*L)}
    limits=[]
    for row,cap in zip(rows,top):
        head=0
        for e,co in row.to_dict().items():
            j=cap-int(e[2]+2*e[3]+e[4]+2*e[5])
            assert j>=0
            if j:continue
            assert not any(e[8:])
            head+=sp.Rational(str(co))*L**int(e[0])*b**int(e[1]-e[0])*u**int(e[3])*v**int(e[4])*k**int(e[5])*T0**int(e[6])*y**int(e[7])
        assert not sp.cancel(head.subs(center))
        limits.append(head)
    assert sp.cancel(sp.Matrix(limits[:4]).jacobian([v,b,k,u]).det().subs(center)-27*y**7/(33554432*L**5))==0
    assert sp.expand(limits[-1]-3*u**5*(20*b+y)/8)==0
    par={j:0 for j in range(6,37)}
    par.update({6:1,7:2})
    mat=[]
    for row,cap in zip(rows,top):
        near=0
        for e,co in row.subs(par).to_dict().items():
            j=cap-int(e[2]+2*e[3]+e[4]+2*e[5])
            if j>1:continue
            near+=sp.Rational(str(co))*b**int(e[1]-e[0])*u**int(e[3])*v**int(e[4])*k**int(e[5])*t**j
        mat.append([near.diff(q).subs(center).subs({L:1,T0:1,y:2,t:0}) for q in (v,b,k,u,t)])
    assert sp.Matrix(mat).det()==sp.Rational(1338903,4398046511104)
    print("Transverse toric boundary point certified; fourth upper bound is 1251.")


if __name__=="__main__":
    samples()
    upper()
