"""L17b. Exact signs on the continuous interval 5/6 <= r <= 1."""
import sympy as S

assert __debug__
x,r,u=S.symbols("x r u")
alpha=S.Rational(5,6)
basis=[x**2,x**3,x**4,S.Integer(1)]
den=lambda y:x**4+y*x**3+y**2*x**2+y**3*x+y**4
nodes=(x-1)**2*(x-r)**2
def jet(f):
    return [S.diff(f,x,k).subs(x,z) for z in (1,r) for k in (0,1)]
inv=S.Matrix([jet(f) for f in basis]).T.inv()
def check(h):
    n,d=S.fraction(S.cancel(S.cancel(h).subs(r,(alpha+u)/(1+u))))
    for p in [n,d]:
        poly=S.Poly(p,u,domain=S.QQ)
        assert poly.nth(0)>0 and poly.LC()>0 and min(poly.all_coeffs())>=0

R=2*r**6+12*r**5+24*r**4+29*r**3+24*r**2+12*r+2
T=den(1).subs(x,r)
check(1-R/(5*T**2))

for y,margin in [(1,S.Rational(2,25)),(r,0)]:
    d=den(y); n=2*x**4*y**4
    coeff=[S.factor(b) for b in -inv*S.Matrix(jet(n/d))]
    A,B,C,E=coeff
    assert S.cancel(B-2*(r-1)*R/(5*T**2)*(1 if y==1 else -r**2))==0
    check(-A)
    Q=S.cancel((n+d*sum(c*b for c,b in zip(coeff,basis)))/nodes)
    assert not S.denom(Q).has(x)
    assert S.cancel(n+d*sum(c*b for c,b in zip(coeff,basis))-nodes*Q)==0
    Q=S.Poly(Q-d*margin,x)
    assert Q.degree()==4
    for c in Q.all_coeffs():
        check(c)
    print("exact Hermite margins PASS, y =",y,"margin =",margin)
assert (1-alpha**3)**2/(4*alpha**2)<S.Rational(1,8)
assert alpha**2/(1+alpha**2)>S.Rational(2,5)
assert S.Rational(4,7)*(1-alpha)**2<S.Rational(4,125)
print("linear correction and angular margins PASS")
