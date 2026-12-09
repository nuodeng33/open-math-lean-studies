"""Exact high combinations lower the strong-tie q-pole threshold."""
from pathlib import Path
src=Path(__file__).with_name('outer-beta3-early-even-fast-t-next.py').read_text()
exec(src)
T17=P[17].coeff_monomial(t)
Q2=E.coeff_monomial(q*q)
B0=P[19].coeff_monomial(1)
n=8*d[2]-3*Y[2]
Z2=expand((Q2-Q(20,3)*n*T17).xreplace(change))
assert not Z2.has(d[7])
assert B1.coeff(d[9])==2 and T17.coeff(d[7])==3 and not T17.has(d[9])
c9=B0.coeff(d[9])/2
B=expand(B0-c9*B1)
c7=B.coeff(d[7])/3
B=expand((B-c7*T17).xreplace(change))
assert not B.has(d[7],d[9])

# Check monomial valuations at e=0 and 2/3; d4 is integral, so these are conservative.
weights={z:w for z,w in boxes.items() if z!=d[3]}
weights[m]=(3,0)
def bound(expr,k0,k1,strict=False):
    for exp,c in Poly(expand(expr),*weights).terms():
        if not c: continue
        w0=sum(weights[z][0]*ee for z,ee in zip(weights,exp))
        w1=sum(weights[z][1]*ee for z,ee in zip(weights,exp))
        top=w0+Q(2,3)*w1
        assert w0>=k0 and top>=k0+Q(2,3)*k1,(w0,w1,exp)
        if strict: assert w0>k0 or top>k0+Q(2,3)*k1,(w0,w1)
assert not c9.has(m)
bound(c9,0,0)
bound(c7.xreplace(change),0,1)
for X in (Z2,B):
    J=Poly(X,m)
    bound(J.coeff_monomial(1),3,2,True)
    bound(J.coeff_monomial(m),0,1)
    for j in range(2,int(J.degree())+1):
        bound(J.coeff_monomial(m**j),0,0)
def lead(f,target):
    y=0
    for exp,c in Poly(f,*boxes).terms():
        if not c: continue
        w0=sum(boxes[z][0]*ee for z,ee in zip(boxes,exp))
        w1=sum(boxes[z][1]*ee for z,ee in zip(boxes,exp))
        assert w0>=target[0] and w0+2*w1>=target[0]+2*target[1]
        if (w0,w1)==target:
            for z,ee in zip(boxes,exp): c*=z**ee
            y+=c
    return expand(y)
prof={d[4]:0,d[7]:0,d[3]:3*Y[3]/8,d[9]:Y[3]*d[6]/8,d[11]:Y[3]*d[8]/8}
assert expand(lead(E.coeff_monomial(q),(3,1)).subs(prof))==0
assert expand(lead(P[17].coeff_monomial(q*q),(3,0)).subs(prof))==0
for j in [0,1]:
    lead(P[17].coeff_monomial(q**j),(3,0))
print('215: exact removals bound B0 and the q² coefficient above 3+2e for the qualifying tied places.')
print('215: the q coefficient of R also cancels at e+3 on the actual profile.')
