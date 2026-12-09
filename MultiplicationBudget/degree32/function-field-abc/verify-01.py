import sympy as S
xi,q,n,h,s,M,W=S.symbols("xi q n h s M W")
u=n+3*h*s/2
d=-u/(2*xi)-3*h*M/(4*xi**2)
G=9*h**2*M/(16*xi**2)-3*W+3*h*u/(4*xi)+S.Rational(3,2)*n*s+S.Rational(9,8)*h*s**2
delta=M*G/(4*xi**2)
b=u**2+12*M*W-6*M*n*s-S.Rational(9,2)*M*h*s**2
assert S.cancel(4*xi**2*((q**2-d)**2-4*delta)-((2*xi*q**2)**2+(4*xi*u+6*h*M)*q**2+b))==0
assert S.diff(b,W)==12*M
print("Exact polynomial identities passed. Geometric/valuation deductions: see proof; not a Lean check.")
