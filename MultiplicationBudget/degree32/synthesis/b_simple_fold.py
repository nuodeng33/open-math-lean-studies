"""Simple B fold. Integer and F_101 arithmetic, no sampled root-count estimates."""
from fractions import Fraction
from math import comb,lcm,gcd
import sympy as sy
from flint import fmpz_mat,nmod_mat,nmod_poly
from b_beta_orientation import out,pencil
from b_beta_critical import critical_system,eliminate,C,a,b
from b_beta_directions import limit
from ac_flag_signs import sextic
from c_wall_duals import candidate
from c_norm_filter import conormal_test

pt=[7,4,-4,4,6,-5,-7,6,7,-6,4,-2,3,7,3,6,3,2,-3,3,5,5,5,-7,-4,39,1,-3,7,4,-3]
Y=out(pt)


def derivative(t):
    # Forward differences of orders 1..15 exactly differentiate degree <=15.
    n=15
    d=lcm(*range(1,n+1))
    mat=[]
    y=out(t)
    for j in range(31):
        arg=t[:]
        p=[0]*31
        for i in range(1,n+1):
            arg[j]+=1
            z=out(arg)
            for ii in range(31):
                p[ii]+=(z[ii]-y[ii])*((-1)**(i+1)*comb(n,i)*(d//i))
        assert not any(k%d for k in p)
        mat.append([k//d for k in p])
    return fmpz_mat(mat)


def fold():
    mat=derivative(pt)
    def value(r8):
        pp=fmpz_mat(mat)
        for j in range(7):
            pp[j,6-j]+=r8-pt[25]
        return int(pp.det())
    cc=value(0)
    bb=(value(1)-value(-1))//2
    aa=value(1)-bb-cc
    assert value(8)==64*aa+8*bb+cc
    d=gcd(aa,bb,cc)
    assert [aa//d,bb//d,cc//d]==[-102447999906591503759316,
        477368536059115319626310609485,24937026670969550236253388696964620]
    assert bb*bb-4*aa*cc>0
    assert value(pt[25])%101==0 and (2*aa*pt[25]+bb)%101==24
    mat0=nmod_mat([[int(c)%101 for c in row] for row in mat.tolist()],101)
    assert mat0.rank()==30
    left=mat0.transpose().nullspace()[0]
    w=[int(left[j,0]) for j in range(31)]
    assert w[-1]==1
    arg=[i+101*j for i,j in zip(pt,w)]
    assert ((int(derivative(arg).det())-value(pt[25]))//101)%101==55
    right=mat0.nullspace()[0]
    m=[int(right[j,0]) for j in range(31)]
    m=[j*pow(m[-1],-1,101)%101 for j in m]
    print("Fold: positive real discriminant, modular rank 30, slopes 24 and 55.")
    return m


def guards(m):
    assert m[3]==9 and m[30]==1
    M,N,p=Y[30],Y[29],Y[27]
    assert (M,N,p,(7*M*N-8*p)%101)==(33,26,702,87)
    assert (24*m[8]+6*M*m[6]+6*N*m[5]-4*M*N*m[3]+38*p*m[3]*pow(7,-1,101))%101==7
    assert conormal_test(m,[int(y)%101 for y in Y])==(40,[7,41,62,67,51],16)
    assert limit(5,m)==(42,100) and limit(6,m)==(41,100)
    assert [candidate(m,j) for j in (1,2,4)]==[(24,96),(58,47),(50,86)]
    ts,dd,f,g,s=pencil(Y,m)
    assert dd==18*s**2+13*s+92 and f.degree()==5 and g.degree()==7
    assert f(0)==26 and f.gcd(g)==1
    P=sextic(list(map(Fraction,Y)))
    P0=nmod_poly([int(j)%101 for j in P.all_coeffs()[::-1]],101)
    assert P0.degree()==6 and Y[29]%101!=0
    assert P0==59*(s**2+74*s+91)*(s**4+80*s**3+27*s**2+76*s+13)
    assert sorted((p.degree(),e) for p,e in P0.factor()[1])==[(2,1),(4,1)]
    print("A residual sextic, C anisotropy and guards, B infinity exclusions checked.")


def finite(m):
    polys,h,T,V,P,R,L,det=critical_system(Y,m)
    den=73*a+41
    num=-98*a-35
    assert det==13 and polys[0]==b*den-num and den.gcd(num)==1
    def bcut(pp):
        return eliminate(pp,b,num,den)
    h0=bcut(h)
    hb=bcut(polys[1])
    assert all(sum(mm[2:])<=1 for mm in hb.monoms())
    assert hb.derivative(3).gcd(hb.derivative(4))==a+31
    assert den==73*(a+31)
    assert h0==32*(a**2+38*a+70)
    assert pow((38**2-4*70)%101,50,101)==100
    def red(pp,slot=4):
        return eliminate(bcut(pp),C.gen(slot),-hb.subs({slot:0}),hb.derivative(slot))
    for slot in (3,4):
        co=hb.derivative(slot)
        tr=[red(pp,slot) for pp in polys[2:6]]
        res=[tr[0].resultant(pp,2) for pp in tr[1:]]
        rs=[res[0].resultant(pp,7-slot) for pp in res[1:]]
        d=rs[0].gcd(rs[1])
        special=(a+30)*(a+80) if slot==3 else (a+34)*(a+88)
        assert co==(8 if slot==3 else 91)*(a+31)*special
        assert d==(a-7)*(a**2+38*a+70)**4*special**48*(a+31)**192*(a+44)**(6 if slot==3 else 0)
    assert hb.derivative(4).subs({0:57})==67
    assert hb.derivative(4).subs({0:7})!=0
    sx=sy.symbols("i f")
    def convert(pp):
        hh=red(pp).subs({0:7})
        assert all(not (mm[0]+mm[1]+mm[4]) for mm in hh.monoms())
        return sum(int(c)*sx[0]**mm[2]*sx[1]**mm[3] for mm,c in hh.to_dict().items())
    gg=sy.groebner([convert(pp) for pp in polys[2:8]],*sx,modulus=101)
    assert list(gg)==[sx[0]-32,sx[1]+23]
    ans={0:7,1:4,2:32,3:78}
    assert hb.subs(ans)==55*C.gen(4)+88
    ans[4]=59
    assert not any(pp.subs(ans) for pp in polys)
    def val(pp):
        if type(pp) is int:return pp%101
        return int(pp.subs(ans).leading_coefficient())
    assert (val(h),val(P[11]),val(R[11]))==(15,45,84)
    D0,V0,_,_,_,Ps,Rs,_=out(pt,True)
    assert D0[0]==49 and [val(yy) for yy in T[1:]]==[v0%101 for v0 in D0[1:]]
    assert [val(yy) for yy in V]==[v0%101 for v0 in V0]
    assert (val(L[6]),val(L[5]),val(L[3]))==(9,92,30)
    assert pt[18]==-3 and pt[30]==-3
    assert all((val(P[j])-98*val(V[j] if j<=8 else 0)-Ps[j])%101==0 for j in range(12))
    assert all((val(R[j])-49*val(P[j])+49**2*val(V[j] if j<=8 else 0)-
                (Rs[j] if j<len(Rs) else 0))%101==0 for j in range(12))
    print("Resultant gcds 303,297. Unique residual point, h=15, c=49, z=-3.")


if __name__=="__main__":
    lam=fold()
    guards(lam)
    finite(lam)
