"""A pencil, large physical K, bounded K^(3/2) amplitudes. Exact QQ replay."""
from itertools import combinations
from functools import lru_cache
from flint import fmpq_poly, fmpq
from a_real_finite_flag import sp, cv, sy
from a_ray_index import eval1, sign
from a_shift_high import ee, twin
import a_linear_large as ll
import a_quadratic_large as qq
from a_uniform_axis import eps, v, E, L, G, delta

X,Y,H,g=sy[1:5]
d,s=sp.symbols("d s")
labels={j:23-j for j in range(7,22)}
labels.update({j:51-j for j in range(22,35)})
weights=[8,14,15,12,24,3,2,*labels.values()]
for poly,h in zip(ee+[twin],[29,38,39,41,65,65,67,68]):
    assert {sum(a*b for a,b in zip(mm,weights)) for mm in poly.monoms()}=={h}



def zero_corner():
    # Reuse the existing two-filtration identifications; omit the last row.
    ll.check()
    qq.check()
    x=sp.Symbol('x')
    data=[
        [[2*x-1,4*(2*x-1),-6],
         [16*x-5,-12,-16*x-20],
         [8*x*x+4*x-1,32*x*x-32*x+4,16*x*x-16*x+2],
         [x*(4*x-1),4*x*(4*x-1),0]],
        [[(2*x-1)/4,2*x-1,sp.Rational(3,8)],
         [-2*(2*x-1)-sp.Rational(3,4),3,-x-sp.Rational(5,4)],
         [x*x-x+sp.Rational(1,8),4*x*x+2*x-sp.Rational(1,2),
          x*x/2-x/2+sp.Rational(1,16)],
         [-2*x*x+x/2,-8*x*x+2*x,0]]]
    for mat in data:
        a=sp.Matrix(mat)
        assert sp.degree(sp.gcd_list([a[list(I),:].det() for I in combinations(range(4),3)]),x)==0


zero_corner()

def filter5(side):
    D=2*G-2*L**2-delta
    C=(4*G**2+4*G*L**2-delta*G+4*L**2*delta)/2
    p,q=v[21]-4*v[6],v[20]-4*v[5]
    r=D*E[5]-C*(p*E[2]-q*E[1])
    assert not r%eps and r.degrees()[4]<=2
    return (ll if not side else qq).linearize(r//eps)


def chart(side):
    rows=(ll if not side else qq).rows
    small,big,m,last,e,h=(1,2,37,7,5,3) if not side else (2,1,38,6,2,2)
    Z=sy[big]
    cut={0:0,m:0,40:0,**{j:0 for j in labels}}
    D=2*G-2*L**2-1
    res=[2*v[1]*v[2],D*v[small],D*v[big]-4*L**3-3*L,
         4*v[1]*v[2]*L+(12*L**2+3)*v[small]]
    assert [rows[i].subs(cut) for i in (0,small,big,3)]==res
    assert rows[last].derivative(22)==2*eps**6*v[big]
    assert rows[0].degrees()[4]==0 and rows[big].degrees()[4]==1
    assert rows[small].degrees()[4]==rows[3].degrees()[4]==1
    assert (G*rows[3]+2*rows[4]+rows[5]).degrees()[4]==1
    wt={0:e,small:5,m:5,40:5,**labels}
    for i in (0,1,2,3,4,5,last):
        for mm in rows[i].monoms():
            n=sum(mm[j]*k for j,k in wt.items())-(5 if i!=big else 0)
            assert n>=0 and n%h==0
            if i!=big and not (mm[small] or mm[m] or mm[40]):
                assert mm[0]
                if side:
                    assert sum(mm[j]*k for j,k in labels.items())>=3
    cut[small]=0
    def part(row):
        a=[row.derivative(i) for i in (small,m,40,0)]
        if side:
            a[3]=a[3].derivative(20)
        return [cv(y.subs(cut)) for y in a]
    M=sp.Matrix([part(rows[i]) for i in (0,small,3,4,5,last)])
    combo=g*M[2,:]+2*M[3,:]+M[4,:]
    T=M[1:3,:].col_join(combo).applyfunc(lambda x:sp.expand(x).coeff(g,1))
    P=M[0,:].col_join(T).subs(Z,0)
    assert sp.expand(P.det()-(-1 if side else 4)*H*(2*H-1)*(2*H+1)*(4*H**2+3))==0
    for j in (-1,1):
        assert P[:,:3].subs(H,sp.Rational(j,2)).rank()==3
    u=filter5(side)
    if side:
        for mm in u.monoms():
            assert mm[small] or mm[m] or mm[40] or any(mm[j] for j,k in labels.items() if k%2)
        u=u.derivative(20)
    u=cv(u.subs(cut))
    assert sp.expand(u.subs(Z,0).coeff(g,2)-(3 if side else 12)*(4*H**2+1))==0
    # Multiply every row after row zero by Z; columns 0 and 3 divided by Z.
    gg=sp.Rational(1,2)+d**2*s+2*d**3*s+3*d/2
    def change(x):
        val=sp.cancel(x.subs({H:d*Z,g:gg.subs(s,Z**2)}))
        assert all(n%2==0 for (n,),_ in sp.Poly(val,Z).terms())
        return val.subs(Z**2,s)
    assert change(cv(rows[big].subs(cut)))==0
    M=sp.Matrix(6,4,lambda i,j:change(M[i,j]*Z**(int(i!=0)-int(j in (0,3)))))
    # Independent reconstruction: use the monomials of the normalized rows
    # directly, without differentiation or changing matrix columns.
    x0,p0,j0,c0=sp.symbols("x0 p0 j0 c0")
    for i,k in enumerate((0,small,3,4,5,last)):
        terms=sum(sp.Rational(str(coeff))*sp.prod(sy[j]**a for j,a in enumerate(mm) if a)
                  for mm,coeff in rows[k].to_dict().items()
                  if sum(mm[j]*a for j,a in wt.items())==5)
        raw=terms.subs({sy[small]:x0/Z,sy[m]:p0,sy[40]:j0,sy[0]:c0/Z,sy[20]:1})
        assert sp.expand(change(raw*(Z if i else 1))-(M[i,:]*sp.Matrix([x0,p0,j0,c0]))[0])==0
    return M,change(u)


m,f=chart(False)
n,fq=chart(True)
n[:,3]*=-4
n[3,:]+=n[4,:]
n[4,:]*=-1
assert not any((n-m).applyfunc(sp.expand))
F=sp.expand(m[4,3]*m[1,0]-m[4,0]*m[1,3])
assert sp.expand(F-f)==sp.expand(F-4*fq)==0

assert sp.gcd_list([m[list(I),:].subs(d,0).det() for I in combinations(range(5),4)])==s
mins=[m[list(I),:2].det() for I in combinations(range(5),2)]
assert list(sp.groebner(mins,d,s,domain=sp.QQ))==[1]
Bdet=sp.exquo(sp.expand(m[:4,:].det(method="berkowitz")),s,s)
resultant=sp.resultant(F,Bdet,s)
N=sp.exquo(resultant,-sp.Rational(21,32)*d**15*(2*d-1)*(2*d+1)**3,d)
assert sp.degree(N,d)==25 and sp.LC(sp.Poly(N,d))==38963943309312
for x in (-1,1):
    a=sp.Rational(x,2)
    assert sp.gcd(F.subs(d,a),Bdet.subs(d,a),s)==s+3
R=sp.subresultants(F,Bdet,s)[-2]
C0,D0=sp.Poly(R,s).all_coeffs()
assert all(sp.gcd(N,a,d)==1 for a in
           (d*(4*d*d-1),N.diff(d),C0,sp.Poly(F,s).LC(),sp.Poly(Bdet,s).LC()))
r=sp.rem(-D0*sp.invert(C0,N,d),N,d)
def redN(e):
  v=sp.Poly(e,s)
  a0=sp.S.Zero
  for c0 in v.all_coeffs():a0=sp.rem(a0*r+c0,N,d)
  return a0
def rr(a,b):return sp.rem(a*b,N,d)
A=m[:3,[0,1,3]]
vv=-m[:3,2]
den=redN(A.det())
def sol(j):
 B=A.copy()
 B[:,j]=vv
 return rr(redN(B.det()),sp.invert(den,N,d))
xn,qn,cn=[sol(i) for i in range(3)]
V0=[xn,qn,1,cn]
def norm(B):return B.applyfunc(redN)
def few(B):
 return sp.Matrix([sum(rr(c,v0) for c,v0 in zip(row,V0)) for row in B.tolist()])
mv=few(norm(m))
assert not any(mv[:5]) and redN(F)==redN(Bdet)==0
der=norm(m[:5,[0,1,3]]).row_join(few(norm(m[:5,:].diff(d)))).row_join(few(norm(m[:5,:].diff(s))))

def aspoly(e):return fmpq_poly([fmpq(str(j)) for j in reversed(sp.Poly(e,d).all_coeffs())])
def derdet(der):
 mat=[[aspoly(e) for e in row] for row in der.tolist()]
 p=aspoly(N)
 @lru_cache(None)
 def go(cols):
  if not cols:return fmpq_poly([1])
  return sum(((-1)**i*v*go(cols[:i]+cols[i+1:]) for i,j in enumerate(cols) for v in [mat[5-len(cols)][j]]),fmpq_poly())%p
 return sum(sp.Rational(str(b))*d**i for i,b in enumerate(go(tuple(range(5)))))
det=derdet(der)

assert all(sp.gcd(N,v0,d)==1 for v0 in (r,den,xn,qn,cn,mv[-1],det))
roots=sp.Poly(N,d).intervals(eps=sp.Rational(1,10**85))

assert len(roots)==15
table=[]
for I,k in roots:
    assert k==1
    if sign(eval1(sp.Poly(r,d),I))==1:
        table.append(tuple(sign(eval1(sp.Poly(t,d),I)) for t in (xn,qn,cn,mv[-1],det)))
assert table==[(1,1,-1,-1,1),(-1,1,1,-1,-1),(1,-1,1,-1,1),
               (1,-1,-1,-1,1),(1,1,1,-1,1)]
assert sum(c*w*j for _,_,c,w,j in table)==1
print("Two charts, 25 simple shapes each, 15 real d and 5 with s>0. Signed sum +1.")

# Source determinant, columns B,P,C,d,Z,G,rho, at fixed target.
def orientation(quad):
    X,P,C,d,Z,G,r,A=sp.symbols("B P C d Z G r A")
    e=2 if quad else 5
    eps=r**e*C/(A*Z)
    U=X*r**5/Z
    core=[Z,U] if quad else [U,Z]
    b,a=[-P*r**2/4,1/r**2] if quad else [1/r**3,-P*r**3/4]
    K0=1/(r**8*eps**2)
    u,w=core[0]/(eps**3*r**14),core[1]/(eps**3*r**15)
    coords=[K0,u,w,d*Z/(eps**3*r**12),G/(eps**6*r**24),b,a]
    for x in coords:
        assert sp.cancel(x.subs(Z,-Z)-x)==0
        assert x.as_powers_dict().get(r,0)%(2 if quad else 3)==0
    J=sp.factor(sp.Matrix(coords).jacobian([X,P,C,d,Z,G,r]).det())
    E=344 if quad else 345
    den=sp.factor(J*r**E*eps**78*r**(-30)*Z**4*K0**12*(u if quad else w))
    beta,h=(1,2) if quad else (sp.Rational(3,2),3)
    assert sp.cancel(den-beta*C**33*r**(102*h-1)/(A**34*Z**29))==0
    assert 24+6*e==18*h


for side in (False,True):
    orientation(side)
print("Both descent exponents and orientation denominators verified.")
