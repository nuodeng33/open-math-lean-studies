"""Degree and signed boundary of the reciprocal-g curve. Exact QQ checks."""
import sympy as sp
from a_reciprocal_g import lim
from a_shift_high import ctx,K,l,b,a,q,p,A,M,T,R,B,S,one,zero
eqs,_=lim()
rho,U,V,D,W,u,v,k,r,t,X=sp.symbols("rho a b L Y u v k r tau X")
tags=sp.symbols("t0:35")
def poly(h):return sum(sp.Rational(str(c))*U**m[6]*V**m[5]*k**m[0]*D**m[3]*sp.prod(tags[i]**n for i,n in enumerate(m) if n and i>=7) for m,c in h.to_dict().items())
def trs(f,n):
 g=0
 for mm,c in f.to_dict().items():
  j=sum(mm[22:])
  assert j<=1 and mm[0]+mm[3]+j>=n
  m=(mm[0]+mm[3]+j-n,*mm[1:])
  g+=sp.Rational(str(c))*U**m[6]*V**m[5]*k**m[0]*D**m[3]*sp.prod(tags[i]**nm for i,nm in enumerate(m) if nm and i>=7)
 return sp.expand(g)
Ts,Bs,Ms,As=map(poly,[T,B,M,2*A])
L0=2*Ts*D-Bs-tags[34]
F=Ts*(D**2-k/4)-Ms+As
C,Y=[trs(e,3) for e in eqs[2:]]
rows=[F,L0,C,Y,Ts]
zeroed={tags[i]:0 for i in range(7,34)}
ph=[sp.factor(h.subs(zeroed).subs(tags[34],r)) for h in rows]


from a_ray_index import eval1,sign
p0,H=sp.symbols("p H")
cut={U:(tags[21]-p0)/4,V:(tags[20]-H/p0)/4,
     tags[18]:3*(tags[21]*tags[20]-H)/4}
J=C.coeff(D,2)
assert sp.expand(C.coeff(k)-J/4)==0
assert not sp.cancel(J.subs(cut)-2*p0*Bs.subs(cut).diff(p0))
assert not sp.expand(Y.coeff(D,3)-2*(tags[21]-4*U)*(tags[20]-4*V))
assert not sp.expand(Y.coeff(k).coeff(D,1)-3*(tags[21]-4*U)*(tags[20]-4*V)/2)
assert sp.Poly(Y,D,k).total_degree()==3
assert sp.expand(Y.diff(tags[26])-1)==0
assert C.diff(tags[29])==tags[20]-4*V
for h0,d0 in [(F,13),(L0,9),(C,17),(Y,17),(Ts,5)]:
    args=[U,V,D,k,*tags[7:]]
    deg=[2,3,4,8,*range(16,1,-1),*range(21,8,-1)]
    for m0 in sp.Poly(h0,*args).monoms():
        assert sum(i*j for i,j in zip(m0,deg))==d0
        assert sum(m0[19:])<=1
        assert any(m0[j] for j in (1,*range(5,19,2),*range(19,32)))
bcut,acut,mcut=[h0.subs(cut) for h0 in (Bs,As,Ms)]
n9=sp.cancel(p0**4*(acut*bcut+tags[34]*mcut))
assert sp.degree(n9,p0)==9 and sp.expand(n9).coeff(p0,0)!=0
assert sp.cancel(n9.diff(tags[30])-p0**4*bcut)==0
assert sp.cancel(n9.diff(tags[10])-p0**4*tags[34])==0
assert sp.Poly(sp.cancel(p0**3*bcut),p0).degree()==6
assert sp.Poly(sp.cancel(p0**4*bcut.diff(p0)),p0).degree()==6
print("Physical weights, tangent derivative, degree-nine cut and the two sextics checked.")


def head(h,ids):
    return h.subs({tags[i]:0 for i in range(7,34) if i not in ids})


def basis(hs,*vv):
    return list(sp.groebner(hs,*vv,domain=sp.QQ))


def reduced(f,n):
    a,b=sp.cancel(f).as_numer_denom()
    return sp.rem(a*sp.invert(b,n,D),n,D)


def sign_table(n,vals):
    assert sp.gcd(n,n.diff(D),D)==1
    polys=[sp.Poly(reduced(y0,n),D) for y0 in vals]
    assert all(sp.gcd(h0,sp.Poly(n,D)).degree()==0 for h0 in polys)
    return [[sign(eval1(y0,I)) for y0 in polys]
            for I,j in sp.Poly(n,D).intervals(eps=sp.Rational(1,10**30))]


def same_ideal(hs,vs,expected):
    assert basis(hs,*vs)==basis(expected,*vs)


def joint(small):
    if not small:
        n=216*D**3-588*D**2+558*D-193
        s1=5-6*D
        z1=(12*D**2-60*D+44)/3
    else:
        n=324*D**4-300*D**3-884*D**2+750*D-39
        s1=(3-6*D**2)/5
        z1=-(24*D**2-120*D+88)/5
    for e0 in (-1,1):
        var=k if not small else r
        rr=[h.subs({U:e0,(r if not small else k):0}) for h in ph]
        det=sp.Matrix(rr[:3]).jacobian([var,D,V]).det()
        val=z1*(e0*V if small else 1)
        same_ideal(rr[:3]+[v*V-1],(v,var,V,D),[v*V-1,var-val,V**2-e0*s1,n])
        def ev(f):
            h=sp.cancel(f.subs(var,val))
            return sp.rem(h,V**2-e0*s1,V)
        tab=sign_table(n,[s1,z1,ev(rr[3]/V),ev(rr[4]/V),ev(det/(V if small else 1))])
        if small:
            assert tab==[[-1,-1,-e0,e0,1],[1,-1,e0,e0,1],
                         [-1,-1,-e0,e0,1],[-1,1,e0,e0,-1]]
        else:
            assert tab==[[-1,-1,e0,e0,-1]]


def quadratic(small):
    var=k if not small else r
    for e0 in (-1,1):
        def qt(y):
            return sp.expand(head(y,[20]).subs({tags[20]:X,V:v*X,U:e0,tags[34]:r*X})).coeff(X,1)
        rr=[qt(y).subs(k,0) if small else qt(y).subs(r,0) for y in rows]
        h=[sp.expand(y).coeff(v)+sp.expand(y).coeff(r)*r for y in rr[:3]]
        assert basis(h,var,D)==[1]
        z0=(54*D**3-54*D**2-3*D+14)/48 if small else (-108*D**2+84*D+5)/136
        z1=sp.solve(rr[1 if small else 0].subs(v,z0),var)[0]
        n=36*D**4-60*D**3+20*D**2+6*D-3 if small else 216*D**3-348*D**2+198*D-37
        z1=reduced(z1,n)
        stated=(e0*(18*D**2-30*D+11)*(18*D**2-3*D-2)/12 if small else
                (12*D**2-12*D+4)/3)
        assert reduced(z1-stated,n)==0
        same_ideal(rr[:3],(var,v,D),[var-z1,v-z0,n])
        de=sp.Matrix(rr[:3]).jacobian([var,D,v]).det()
        tab=sign_table(n,[z1,*[y.subs({var:z1,v:z0}) for y in rr[3:]+[de]]])
        if small:
            assert tab==[[e0,e0,-e0,1],[-e0,-e0,e0,-1]]
        else:
            assert tab==[[1,e0,-e0,-e0]]


for m in (False,True):
    joint(m)
    quadratic(m)
print("Both joint and both quadratic charts, full ideals, units and signs checked.")


def linear():
    # D=s, a=s^2*u, rho=s^4*z, r is still independent.
    s,z=sp.symbols("s z")
    def extract(poly,low):
        vars=[U,V,D,k,*tags[7:]]
        wt=[2,0,1,68,*[4*j for j in range(16,1,-1)],*[4*j for j in range(12,-1,-1)]]
        coeffs=[u,1,1,t*z**17/r,*[z**(23-j)*tags[j] for j in range(7,22)],
                *[r*z**(34-j)*tags[j] for j in range(22,34)],r]
        val=0
        for mm,c0 in sp.Poly(poly,*vars).terms():
            h=sum(a*b for a,b in zip(mm,wt))
            assert h>=low
            if h==low:
                val+=c0*sp.prod(a**b for a,b in zip(coeffs,mm))
        return sp.expand(val.subs(r,4))
    assert [extract(f,n) for f,n in zip(rows,[4,0,2,2,2])]==[
        10*u**2+12*u+4*z*tags[33],0,24-16*u,28-24*u,12*u]
    assert basis([h.subs({U:0,V:1}) for h in ph[:3]]+[k*r],r,k,D)==[r-4,k,D**2]
    assert 10*sp.Rational(3,2)**2+18==sp.Rational(81,2)
    a1=s**4*z
    src=sp.Matrix([a1**9*t/r,s/a1**4,1/a1**3,s**2*u/a1**2])
    assert sp.factor(src.jacobian([r,z,u,s]).det())==3*s**2*t/(r**2*z)
    print("Linear head and the order-ten chart checked.")


def orientation():
    e,s,S=sp.symbols("e s S")
    for qu in (0,1):
        for sm in (0,1):
            b1=v if not qu else v*S*s**3
            h1=r if not qu else r*S*s**3
            src=sp.Matrix([k/s**8 if not sm else s**9*t/h1,D/s**4,b1/s**3,e/s**2])
            jac=src.jacobian([k if not sm else r,D,v,s])
            assert sp.factor(jac.det())==(2*e*t/(r**2*s) if sm else
                                        (-2*S*e/s**15 if qu else -2*e/s**18))
    # The cut. Use columns K,ell,T,p and perform the L pivot.
    b0,df,dc=sp.symbols("B Np Cl")
    mat=sp.Matrix([[0,0,0,k*df/(p0**4*b0)],[-b0/2,0,0,0],
                   [0,dc,0,0],[0,0,1,0]])
    assert sp.cancel(mat.det()*12*p0-6*k*df*dc/p0**3)==0
    assert 6*(3+5+5)+3*25+4*8+3*11+4*4+10==244
    print("Source and cut determinants, total pole mass 244.")


linear()
orientation()
