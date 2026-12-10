from sympy import expand, symbols
p,q,L=symbols('p q lambda')
G=30*(p-q)**2-50*(p-q)*L-3*L**2+10*q*q
U=6*(p-q)-5*L
assert expand(6*G-(5*(U**2+12*q*q)-143*L*L))==0
assert 143%5!=0
assert all((a*a+3*b*b)%5 for a in range(5) for b in range(5) if a or b)
print('MF25_ANGULAR_NORM_OBSTRUCTION_EXACT_OK')
