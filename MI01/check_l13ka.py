"""L13k-a: exact polynomial identities.  No sampling, and not a proof of MI-01."""
import sympy as sp

k, a, b, sigma = sp.symbols("K a b sigma")
t = k + 1
c = k/2
# Taylor of the minimum-value contraction (2); h is the value of B_1 at X=1.
x, z, r, u, h = sp.symbols("s z r u h")
A = 1 - z*x
tau = u*(1 + k*x + k*(k-1)*x*x/2)
W = (z-r)*(x+c*x*x) - (1-sigma)*u/t - tau*(sigma+k/t*(1-sigma)*(1+x))
Q = sp.Poly(sp.expand((1-tau)**2),x)
S = sp.Poly(sp.expand(A+W),x)
R = sp.Poly(sp.expand((W+tau*A)**2),x)
d = 1-u
tar = r*r/d - c*(z-r+(k+sigma-2)*u) + (z*d-r)**2/(d*(d*h-u))
assert sp.factor(S.nth(0)-d)==0 and sp.factor(R.nth(0))==sp.factor(R.nth(1))==0
assert sp.factor(Q.nth(0)-d*d)==0 and sp.factor(Q.nth(1)-S.nth(1)*d-d*(r-k*u))==0
assert sp.factor(Q.nth(2)-S.nth(2)*d-S.nth(1)*(r-k*u)+R.nth(2)/(h*d-u)-d*tar)==0
print("PASS (1)-(2) derivative coefficients 0,1,2")
# Check expansion after the chord bound (including both linear terms).
m,v,C=sp.symbols("m v C")
T=C-(1+c)*m
ell=t*m/2
lin=1-(2+c)*C*v+(1+c*(sp.Rational(9,2)-sigma))*m*v
chi=v*(ell+c*m/(1-m*v))
rational=lin+v**2*(T**2/(1-m*v)+c*(T/(1-m*v)-ell)**2/(1+z-chi))
assert sp.factor(tar.subs({r:C*v-1,u:m*v,h:(2*(1+z)-t*m*v)/k})-rational)==0
print("PASS (2) chord expansion")
# Support-plane residue (6).  Parenthesization keeps all exponents integral.
M,ga,lam,s=sp.symbols("M gamma lambda jump")
y=1+z*s
beta=lam-s
h0=1+c*(1-beta)
h1=1+c*(1-lam)
f=y**2*(h1+ga)/(1-M*h1*y)
f0=(h0+ga)/(1-M*h0)
fy=(h0+ga)*(2-M*h0)/(1-M*h0)**2
fh=(1+M*ga)/(1-M*h0)**2
res=(f-f0-fy*z*s+fh*c*beta*s/lam)*(1-M*h0)**2*(1-M*h1*y)/(s*s*(1+M*ga))
expect=h1*z*z-k*z-c*(1-(1+c)*M*y)/lam+ga*(1-M*h0)*z*(z-c*M*y)/(1+M*ga)
assert sp.factor(res-expect)==0
print("PASS (6) exact support-plane residue")
# Verify (9) independently via formal differentiation a*d/da with b=a^K.
def Dt(F):
    return a*sp.diff(F,a)+k*b*sp.diff(F,b)
G=(1-b)/(1-a)
g=G+sigma*b
Z=a*g
C=1+(Dt(G)+k*sigma*b)/g
m=sigma*b/g
T=C-(1+c)*m
ell=t*m/2
h0=1+c/(1+Z)
lin=1-(2+c)*C+(1+c*(sp.Rational(9,2)-sigma))*m
qstar=(Dt(Dt(G))-Dt(G))/(2*g)
D=(qstar-lin)*(1-m*h0)-T*((T-ell)*h0+ell)
expr=4*(1-a)**4*g*g*(1+Z)*D/(k*b*(1+sigma*a-sigma))
table = [
    (0,0, 2,1,0), (0,1, 0,1,2),
    (1,0, -2*t*t,-(3*k*k+6*k+2)/2,-k*t),
    (1,1, 4*k*(k+2),(5*k*k+10*k+1)/2,k*k-k-1),
    (1,2, -2*t*t,-(k*k+2*k+6)/2,k*(k+5)),
    (1,3, 0,-t*t/2,-k*k-3*k-3),
    (2,1, 0,-(2*k+3)/2,-t), (2,2, 2,2*k+3,k),
    (2,3, 0,-(2*k-1)/2,k+3), (2,4, 0,0,-k),
]
p,q,r = [sum(row[n]*a**row[1]*b**row[0] for row in table) for n in [2,3,4]]
assert sp.expand(sp.factor(expr)-((1-sigma)**2*p+2*sigma*(1-sigma)*q+sigma**2*r))==0
print("PASS (9) exact Bernstein decomposition")
j=sp.Symbol("K_minus_8")
derivs = [4*k*t*t*(k+2),2*k*t*(2*k*k+2*k-1),4*k*t*(k*k-k-3)]
for i,F in enumerate([p,q,r]):
    signs=[]
    for row in table:
        coef=sp.sympify(row[2+i])
        if coef==0: continue
        vals=sp.Poly(coef.subs(k,8+j),j).all_coeffs()
        eps=sp.sign(vals[-1])
        assert eps!=0 and all(eps*val>=0 for val in vals)
        signs.append(eps)
    changes=sum(x!=y for x,y in zip(signs,signs[1:]))
    assert changes==[4,5,5][i]
    jets=[sp.factor(sp.diff(F.subs(b,a**k),a,n).subs(a,1)) for n in range(5)]
    assert jets[:4]==[0]*4 and sp.expand(jets[4]-derivs[i])==0
    print("PASS", ("P0","Pm","P1")[i], "sign changes", changes, "jet at 1", jets)
