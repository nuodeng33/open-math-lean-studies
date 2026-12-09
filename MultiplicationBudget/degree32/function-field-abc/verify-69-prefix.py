from sympy import symbols,expand
A,H,y30,y29,y27,c6,c5,c3,d7,c=symbols('A H y30 y29 y27 c6 c5 c3 d7 c')
prefix=d7-c3-c6*H-c5*A+2*c6*c5
Y27=c3+2*d7+2*A*H+2*H*c6+2*A*c5
exact=3*d7-y27+6*A*H-3*H*y30-3*A*y29+2*y30*y29
assert expand(exact.subs({y30:c6+2*A,y29:c5+2*H,y27:Y27})-prefix)==0
assert expand(prefix.subs({d7:d7+4*c*H,c3:c3+2*c*c5,c6:c6+4*c,A:A+6*c}, simultaneous=True)-prefix)==0
print('exact high27 identity and covariance verified')
