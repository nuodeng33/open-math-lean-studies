"""No odd residue field ramification of the ordered B map at the beta wall.
All finite calculations here are over F_101; the accompanying proof first
excludes nonintegral coordinates at this second valuation.
"""
import sympy as sy
from flint import nmod_mpoly_ctx,nmod_mat
from quarter_jet import div,mul,add,scale
from b_beta_orientation import jac,out
from b_beta_directions import limit
from c_norm_filter import conormal_test

pt=[1,5,3,-5,-5,5,-4,1,4,-2,-4,0,0,3,-2,2,1,5,-5,-3,-4,-4,3,1,4,5,-4,-2,-2,-4,0]
Y,m,det=jac(pt)

def checks():
    assert det==41 and m[3]==91 and m[30]==1
    assert conormal_test(m,[j%101 for j in Y])[0]==3
    assert limit(5,m)==(18,100) and limit(6,m)==(72,100)
    M,N,p=Y[30],Y[29],Y[27]
    assert (M,N,p,(7*M*N-8*p)%101)==(5,23,77,88)
    assert (24*m[8]+6*M*m[6]+6*N*m[5]-4*M*N*m[3]+38*p*m[3]*pow(7,-1,101))%101==98
    print("Second witness: determinant, three nonsquares and two unit tests verified.")

p=101
C=nmod_mpoly_ctx.get(('a','b','i','f','g'),p)
a,b,i,f,g=C.gens()
zero=C.constant(0);one=C.constant(1)


def critical_system(Y,m):
    M,N,K=Y[30],Y[29],Y[27]
    k=(M-3*a)*51
    l=(N-3*b)*51
    chi=(-M*N-3*M*b-3*N*a+15*a*b+2*K)*17
    h=chi-a*l-b*k+2*k*l
    H=[zero,zero,zero,chi,zero,b,a,zero,one]
    def act(P,j=0): return sum(v*m[j+s] for s,v in enumerate(P))
    T=[zero]*5+[g,f,chi+a*l+b*k,i,b+l,a+k,zero,one]
    E=[0,1,2,4]
    Mat=nmod_mat([[m[j+s] for j in range(1,5)] for s in E],p)
    rhs=[-act(T,s) for s in E]
    for j,row in enumerate(Mat.inv().tolist(),1):
        T[j]=sum(int(c)*r for c,r in zip(row,rhs))
    assert all(not act(T,s) for s in E)
    V,Y0=div([y*one for y in Y],mul(T,T))
    P,R=div(Y0,T)
    W,L=div(T,V)
    assert V[6]==a and V[5]==b and V[3]==chi and not L[7]
    U=[zero,b-l,a-k,zero,one]
    C0=add(scale(V,h),scale(U,-P[11]))
    C0[0]=zero
    polys=[act(H),act(mul(T,H)),act(mul(T,T)),
           h*((V[4]-a*a)*P[11]+b*P[10]+a*P[9]-P[7])-P[11]*(L[3]-k*L[5]-l*L[6])]
    eh=[(act(mul(T,C0),j),act(C0,j)) for j in E[1:]]
    eh.append((act(mul(T,mul(C0,C0))),act(mul(C0,C0))))
    eh.append((R[11],-P[11]))
    x0,y0=eh[0]
    polys.extend(x0*ty-y0*tx for tx,ty in eh[1:])
    assert len(polys)==8
    return polys,h,T,V,P,R,L,int(Mat.det())


polys,h,T,V,P,R,L,matdet=critical_system(Y,m)
assert matdet==5
den=76*a+35
num=-63*a-89
assert polys[0]==den*b-num and den.gcd(num)==1


def eliminate(pp,vv,n,d):
    j=vv.degrees().index(1)
    degree=pp.degrees()[j]
    if degree<1:return pp
    out0=zero
    for mm,c0 in pp.to_dict().items():
        idx=mm[j]
        m2=(*mm[:j],0,*mm[j+1:])
        out0+=C.from_dict({m2:c0})*n**idx*d**(degree-idx)
    return out0


def bcut(pp):
    return eliminate(pp,b,num,den)


h0=bcut(h)
hb=bcut(polys[1])
assert all(sum(mm[2:])<=1 for mm in hb.monoms())
assert hb.derivative(3).gcd(hb.derivative(4))==a+39
assert den==76*(a+39)
assert h0==50*(a**2+57*a+62)
assert pow((57**2-4*62)%101,50,101)==100


def red(pp,slot=4):
    return eliminate(bcut(pp),C.gen(slot),-hb.subs({slot:0}),hb.derivative(slot))


def resultant_charts():
    for slot in (3,4):
        co=hb.derivative(slot)
        tr=[red(pp,slot) for pp in polys[2:6]]
        res=[tr[0].resultant(pp,2) for pp in tr[1:]]
        rs=[res[0].resultant(pp,7-slot) for pp in res[1:]]
        assert [pp.degrees()[0] for pp in rs]==[560,568]
        d=rs[0].gcd(rs[1])
        special=a**2+(60 if slot==3 else 19)*a+(23 if slot==3 else 76)
        assert co==(22 if slot==3 else 89)*(a+39)*special
        assert d==(a+41)*(a-1)**4*(a**2+57*a+62)**4*special**48*(a+39)**192
    print("Two resultant charts. Both degree-301 gcds certified.")


def remaining():
    sx=sy.symbols("i f")
    for v0 in (1,60):
        assert hb.derivative(4).subs({0:v0})!=0
        def convert(pp):
            hh=red(pp).subs({0:v0})
            assert all(not (mm[0]+mm[1]+mm[4]) for mm in hh.monoms())
            return sum(int(c)*sx[0]**mm[2]*sx[1]**mm[3] for mm,c in hh.to_dict().items())
        gg=sy.groebner([convert(pp) for pp in polys[2:8]],*sx,modulus=101)
        assert list(gg)==([1] if v0==60 else [sx[0]-2,sx[1]-16])
    ans={0:1,1:5,2:2,3:16}
    assert not polys[0].subs(ans)
    assert hb.subs(ans)==77*g+48
    ans[4]=2
    assert not any(pp.subs(ans) for pp in polys)
    def val(pp):
        if type(pp) is int:return pp%101
        return int(pp.subs(ans).leading_coefficient())
    assert (val(h),val(P[11]),val(R[11]))==(95,12,31)
    assert [val(P0) for P0 in T]==[0]+[v0%101 for v0 in out(pt,True)[0][1:]]
    assert val(L[6])==val(L[5])==0 and val(L[3])==val(P[11])
    D0,_,_,_,_,Ps,Rs,_=out(pt,True)
    assert D0[0]==11 and all(pt[j]==v0 for j,v0 in [(18,-5),(19,-3),(21,-4)])
    assert all((val(P[j])-22*val(V[j] if j<=8 else 0)-Ps[j])%101==0 for j in range(12))
    assert all((val(R[j])-11*val(P[j])+121*val(V[j] if j<=8 else 0)-
                (Rs[j] if j<len(Rs) else 0))%101==0 for j in range(12))
    print("Two bivariate bases checked. Unique shape has h=-6, P11=12, c=11, p6=-5.")


if __name__=="__main__":
    checks()
    resultant_charts()
    remaining()
