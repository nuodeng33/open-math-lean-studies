"""J44AU. Exact flags and first jets at the two escaping B branches.
   python3 -B verify-escaping-pair.py [--cross] ; SymPy 1.14.0.
"""
import sys
import sympy as S
A,d,r,c,w,T,U=S.symbols("A d r c w T U")
D=[S.S.One,A,d,r,c]
def series(p,m=13):
    u=[S.S.One]
    for k in range(1,m+1):
        u.append(S.expand(sum(((1+p)*i-k)*D[i]*u[k-i] for i in range(1,min(k,4)+1))/k))
    return [S.expand(sum(S.binomial(S.S.Half,i)*T**i*u[k-3*i] for i in range(k//3+1))) for k in range(m+1)]
f=series(-S.S.Half)
g=series(S.S.Half)
h=series(-3*S.S.Half,7)
G=g[11]
X=2*f[8]
Y=2*(f[9]+A*f[8])
F=S.expand(-2*g[13]+3*A*g[12]+(3*d-15*A**2/4)*G)
J=S.expand((h[5]+5*A*h[4]/2)*(h[5]-3*A*h[4]/2)-h[3]*(h[7]+A*h[6]-15*A**2*h[5]/4))
def eq(u,v):
    assert S.expand(u-v)==0,(u,v)
k=-3*A/2
m=f[2]-d-k*A
eq(h[3],f[3]-r-k*d-m*A)
eq(S.diff(f[7],c),-h[3]/2)
eq(f[2],-d/2+3*A**2/8)
eq(f[1],-A/2)
for e,j in zip((f[7],F,X,Y,G,h[3],J),(7,13,8,9,11,3,10)):
    assert all(sum(i*k for i,k in zip(q,(1,2,3,4,3)))==j for q,a in S.Poly(e,A,d,r,c,T).terms())
print("degrees, Theta6=h3, f7_c=-h3/2: OK")
# Leading base locus of the escaping equations.
f7,F0,X0,Y0,G0=[e.subs(T,0) for e in (f[7],F,X,Y,G)]
eq(f7.subs(A,0),3*r*(4*c-5*d**2)/16)
eq(F0.subs({A:0,c:5*d**2/4}),-d**2*r*(d**3+5*r**2)/8)
eq(Y0.subs({A:0,c:5*d**2/4}),-5*r*(4*d**3+r**2)/8)
P=480*d**3-480*d**2-126*d+157
r0=w+5*d/2-S.Rational(35,24)
c0=5*w/4+5*(-77+72*d+48*d**2)/192+P/(288*w)
def m1(e):
    return S.expand(e.subs({A:1,r:r0}))
eq(m1(f7).subs(w,0),-P/384)
assert S.gcd(P,S.resultant(m1(F0).subs(w,0),m1(Y0).subs(w,0),c))==1
eq(S.cancel(m1(f7).subs(c,c0)),0)
fg,yg,gg,xg=[S.cancel(m1(e).subs(c,c0)*w**i) for e,i in zip([F0,Y0,G0,X0],[3,2,1,2])]
for z in [gg,xg]:
    basis=S.groebner([fg,yg,z,1-U*w],U,w,d,domain=S.QQ,order="grevlex")
    assert list(basis)==[1]
print("base locus off A=r=0: empty (Q unit ideals)")
H=S.Matrix([f[7],F,G])
line={A:0,r:0,T:0}
assert all(e.subs(line)==0 for e in (*H,Y))
Q=48*c**2-120*c+35
eq(X.subs(line).subs(d,1),Q/64)
L=H.jacobian([A,r,T]).subs(line)
pairs=[(0,1),(0,2),(1,2)]
mns=[S.expand(L[list(pair),0:2].det()) for pair in pairs]
assert S.gcd_list([i.subs(d,1) for i in mns])==1
assert any(i.subs({d:0,c:1}) for i in mns)
print("normal A,r rank 2 on the entire base line: OK")
L=L.subs(d,1)
det=L[:2,:2].det()
assert S.gcd(det,Q)==1 and S.Poly(Q,c).is_irreducible
def red(e):
    p,q=S.cancel(e).as_numer_denom()
    return S.factor(S.rem(p*S.invert(q,Q,c),Q,c))
a,b=map(red,-L[:2,:2].inv()*L[:2,2])
aa=(144*c-355)/595
bb=(1548*c-1925)/7140
eq(a,aa);eq(b,bb)
def val(e,i=1):
    return red(S.expand(e.subs({A:a*T,r:b*T,d:1})).coeff(T,i))
y0,g0,theta,j=val(Y),val(G),val(h[3]),val(J,2)
eq(y0,-(132*c-35)/2856)
eq(g0,-(1692*c-665)/114240)
eq(theta,9*(308*c-705)/4760)
eq(j,(232476*c-501827)/226576)
print("Q coefficients: a,b =",a,b)
print("Q coefficients: Y,G,h3,J =",y0,g0,theta,j)
for u in (a,b,y0,g0,theta,j,S.diff(Q,c)):
    assert S.gcd(Q,u)==1
lo,hi=S.Rational(1,3),S.Rational(17,50)
assert Q.subs(c,lo)>0>Q.subs(c,hi)
assert Q.subs(c,2)<0<Q.subs(c,3)
assert g0.subs(c,hi)>0>g0.subs(c,2)
print("g0(c-) positive, g0(c+) negative; both J leads and normal pivots nonzero")

if "--cross" not in sys.argv:
    sys.exit(0)
# Local equations at sources with n a square root.
# Check the 27 original columns at several good reductions; this is a cross-check,
# not the proof of the rank or of the opposite real signs.
p=65521
z=S.symbols("z")
def fp(x):
    u=S.Rational(x)
    return (int(u.p)*pow(int(u.q),-1,p))%p
def coeff(t, i):
    return int(t.nth(i))%p
def poly(v):
    return S.Poly.from_list(list(reversed([int(a)%p for a in v])),z,modulus=p)
def circuit(t):
    A1,B,d1,chi,r1,ss,c1=t[:7]
    i10,i9,i8,i6,i5,i4,i3,i2,i1,i0=t[7:17]
    q,n4,n2,n1,n0,v4,v2,v1,v0,rho=t[17:]
    DD=poly([c1,ss,r1,chi,d1,B,A1,0,1])
    M=poly([i0,i1,i2,i3,i4,i5,i6,chi+A1*i9+B*i10-2*A1*B,i8,i9,i10,0,1])
    N=q*DD+poly([n0,n1,n2,0,n4])
    V=poly([v0,v1,v2,0,v4])
    return DD*(M**2-N**2)+(M+N)*V+rho*DD
rows=[3]+list(range(5,31))
def cross(av,dv,rv,tv,n):
    pt={A:av,d:dv,r:rv,T:tv}
    E=f[7].subs(pt)
    pt[c]=S.cancel(-E.subs(c,0)/S.diff(E,c))
    def ev(v):
        return fp(v.subs(pt))
    uv,vv,gv,jv,hv=map(ev,(X,Y,G,J,h[3]))
    assert (n*n+2*gv)%p==0 and n*uv*vv*jv*hv
    ell=vv*pow(uv,-1,p)%p
    # z denotes X^2 here.
    EP=poly([0]*13+[tv,0,0,1])
    DD=poly([ev(c),rv,dv,av,1])
    M=poly([ev(t) for t in reversed(f[:7])])
    V,R=divmod(EP,M)
    V-=DD*M
    assert V.degree()<=2 and coeff(V,2)==uv and coeff(V,1)==vv
    rho=(coeff(R,4)+av*n*n)%p
    src=[av,0,dv,0,rv,0,ev(c)]+[coeff(M,i//2) if i%2==0 else 0 for i in [10,9,8,6,5,4,3,2,1,0]]+[0,0,0,n,0,uv,vv,0,coeff(V,0),rho]
    # z is now the original indeterminate.
    target={32:1,26:tv,6:ev(F),5:n*uv,3:n*vv}
    actual=circuit(src)
    assert all((coeff(actual,i)-target.get(i,0))%p==0 for i in rows+[31,32])
    mat=[]
    for l in range(27):
        col=poly([0])
        for b,coef in enumerate((-137,300,-300,200,-75,12)):
            a=src[:];a[l]+=b
            col+=coef*circuit(a)
        mat.append([coeff(col,i)*pow(60,-1,p)%p for i in rows])
    def det(M):return int(S.polys.matrices.DomainMatrix.from_Matrix(M).convert_to(S.GF(p)).det())%p
    M=S.Matrix(mat).T
    full=det(M)
    for row,j0 in [(19,1),(15,5)]:
        M[rows.index(row),:]=S.eye(27)[j0,:]
    proj=det(M)
    Qr=S.Matrix([f[7],F,Y-ell*X,2*G*X**2]).jacobian([A,r,c,d])
    red_det=det(Qr.applyfunc(ev))
    assert full*proj*red_det and (full-jv*proj)%p==0
    const=proj*uv**2*pow(n**4*hv*n*uv*red_det,-1,p)%p
    print("T,n,det(full),det(projected),constant modulo 65521:",tv,n,full,proj,const)
    return const
cts=[]
for i in range(1,18):
    pt={A:i,d:2*i-3,r:i+2,T:i+1}
    e=f[7].subs(pt)
    if not S.diff(e,c):continue
    pt[c]=S.cancel(-e.subs(c,0)/S.diff(e,c))
    nv=S.sqrt_mod(fp(-2*G.subs(pt)),p)
    if nv:
        cts.append(cross(i,2*i-3,i+2,i+1,int(nv)))
    if len(cts)==3:break
assert cts==[(-3*2**15)%p]*3
