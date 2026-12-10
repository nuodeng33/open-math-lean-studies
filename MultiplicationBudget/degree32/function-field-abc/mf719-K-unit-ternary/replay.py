from sympy import symbols,expand
x,p,q=symbols('x p q')
N=3*(p-q)**2+q**2
form=3*x*x+50*x*(p-q)-10*N
assert expand(3*form-((3*x+25*(p-q))**2-715*(p-q)**2-30*q*q))==0
squares={i*i%5 for i in range(1,5)}
assert 2 not in squares
assert [(a,b) for a in range(5) for b in range(5) if (143*a*a+6*b*b)%5==0]==[(0,0)]
print('MF719_TERNARY_5_ADIC_ANISOTROPY_CERTIFIED',flush=True)
