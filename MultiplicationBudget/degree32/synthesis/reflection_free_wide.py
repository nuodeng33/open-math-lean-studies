"""Remainder combinations valid without fixing either low displacement."""
from sympy import Poly, expand
from reflection_ratio import (A,B,C,D,H,F,G,J,k,l,r,s,t,c,h,h11,h10,h9,h6,P,out,pi)
K=A-2*k
L=B-2*l
j0=J-k*G-l*F
p=P[11]
n7=C*p-P[7]
q9=expand(h9-A*h11)
q7=expand(pi(out,7)-A*q9-B*h10-C*h11)
row5=pi(out,5)
mix=expand(pi(out,3)-k*row5-l*h6)
def reduce_low(q):
    return expand(q-q.diff(c,s)*h10/2-q.diff(c,r)*q9/2)
q6,q5,q3=[reduce_low(q) for q in (h6,row5,mix)]
def check():
    assert expand(h11-2*r*s+(c-k*s)*p-t*n7)==0
    assert expand(q7.diff(c)-n7)==0
    assert Poly(expand(q7-c*n7-(K*G+L*F+p-j0)*t**2+2*t*(s*G+r*F)),s,r,t).total_degree()<=1
    assert expand(q7.coeff(s,1).subs({t:0,p:0,P[7]:0})-B*P[8]+P[5])==0
    for q,lead,qc,sq in zip((q6,q5,q3),(K*t**3-3*s*t**2,L*t**3-3*r*t**2,h*t**3-4*r*s*t),
                          (-2*F,-2*G,p-2*j0),(-F,-G,p-j0)):
        assert expand(q.diff(c,t)-qc)==0
        assert not q.diff(c).subs(t,0).has(c,s,r)
        rem=expand(q-qc*c*t-lead-sq*s**2)
        assert Poly(rem,s,r,t,c).total_degree()<=2
        assert rem.diff(r,r)==rem.diff(s,s)==0
    assert expand(q5.diff(s,t)-(2*B*F-2*J+2*p))==0
    assert expand(q5.diff(c).subs(t,0)-B*P[8]+P[5])==0
    assert expand(q5.diff(s).subs({s:0,r:0,t:0,p:0,P[7]:0})-
                  (B*(P[6]-A*P[8])+H*P[8]-P[3]))==0
    print('R6, R5, R3 stripped of cs and cr. Cubic and square coefficients checked.')
    print('R7 and R5 slopes give 7*B*(t^2/s)^2 at a wide quadratic shift.')

if __name__=='__main__':
    check()
