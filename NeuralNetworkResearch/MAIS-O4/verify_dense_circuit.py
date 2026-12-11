"""Exact rational dense comparison: 4-simplex trial beats any equilateral triangle.
The implication for global three-feature loss uses the earlier dense global theorem.
No floating-point decision, no full-dimensional global proof here.
"""
import sympy as s
from itertools import combinations
from math import factorial, comb
R=s.Rational
b,a=s.symbols('b a', real=True)

def diff_power(c,co,p,mid):
    out=0
    for n in range(len(co)+1):
        for J in combinations(range(len(co)),n):
            L=c+sum(co[j] for j in J)
            if L.subs({a:1,b:mid})>0:out+=(-1)**(len(co)-n)*L**p
    return out

def moments(mid):
    co=[a,-R(1,2),-R(1,2)]
    T=R(2,factorial(5))*diff_power(b,co,5,mid)/s.prod(co)
    return s.expand(T.subs(a,1)),s.expand(s.diff(T,a).subs(a,1)/2)

def positive_bernstein(poly,x,l,u):
    """Strict positivity on interval via exact coefficients, adaptive bisection."""
    stack=[(l,u)]; accepted=0
    while stack:
        l,u=stack.pop();f=s.Poly(poly.subs(x,l+(u-l)*x),x);d=f.degree()
        B=[sum(f.nth(j)*R(comb(k,j),comb(d,j)) for j in range(k+1)) for k in range(d+1)]
        if min(B)>0:accepted+=1;continue
        assert u-l>R(1,2**18),(l,u,B)
        v=(l+u)/2;stack.extend([(l,v),(v,u)])
    return accepted

# For the centered orthogonal k-simplex projector and dense uniform inputs.
k=4;aa=R(k-1,k);J3=R(6,factorial(k+2)*k**3) # clipping excess sum of k-1 uniforms below 1
L4=R(1,12)-k*(aa+1)*J3/(3*aa**2)
assert L4==R(1,12)-R(7,12960)
# Exact uniform strict margin; the 3-feature symmetric optimum cannot beat L3lower.
L3lower=R(1,12)-R(1,2500)
assert L4<L3lower
B=(1-L3lower)/3
cells=0
for l,u in [(R(0),R(1,2)),(R(1,2),R(1))]:
    H,C=moments((l+u)/2)
    f=s.expand(B*H-C*C)
    cells+=positive_bernstein(f,b,l,u)
    print('beta chamber',l,u,'H=',H,'C=',C)
# beta>=1: ratio decreases, since derivative sign = (3/2)*mu-beta, use exact endpoint.
H,C=moments(R(3,4));assert (B*H-C*C).subs(b,1)>0
# beta<=0: ratio increases up to beta=0 (analytic score covariance proof in note).
H,C=moments(R(1,4));assert (B*H-C*C).subs(b,0)>0
print('Bernstein leaves:',cells)
print('4-simplex loss:',L4,'~',float(L4))
print('auxiliary equilateral lower bound:',L3lower,'~',float(L3lower))
print('PASS')
# The independent row-efficiency bound applies to all three-column fits.
# The 4-simplex trial has total pointwise loss <=1 on the cube.
dense_floor=R(1,12)-R(272,10**6)
S0=R(1,16000)
margin=dense_floor-L4-(4+3*dense_floor)*S0
assert margin>0
print('certified finite-sparsity comparison margin at S=1/16000:',margin)


def verify_larger_simplex(size, envelope_budget, sparsity_limit, expected_gain, margin_floor):
    """Compare a regular dense frame against all circuits one column smaller."""
    tau, bias_error = R(127, 125), -R(1, 500)
    own, off = tau*(size-1)/size, tau/size
    offset = own-R(1, 2)-bias_error
    assert 0 < offset < own < 1
    cube_moment = R(6, factorial(size+2))*sum(
        (-1)**j * comb(size-1, j) * max(0, offset-j*off)**(size+2)
        for j in range(size)
    )/off**(size-1)
    gain = size*(own+1)*cube_moment/(3*own**2) - (size-1)*(tau-1)**2/12 - size*bias_error**2
    assert gain == expected_gain
    ceiling = size*(R(1, 2)-bias_error)**2
    smaller_floor = R(1, 12)-envelope_budget
    trial_loss = R(1, 12)-gain
    margin = smaller_floor-trial_loss-((size-1)*smaller_floor+size*ceiling)*sparsity_limit
    assert margin > margin_floor
    print(f"{size}-column gain {gain}; uniform separation at S={sparsity_limit} > {margin_floor}")


verify_larger_simplex(5, 3*R(23, 100000), R(1, 80000),
                     R(26922279786597304851893, 30935331825419059200000000), R(973, 10000000))
verify_larger_simplex(6, 4*R(23, 100000), R(1, 80000),
                     R(672078824105059336705951, 644566640456192428800000000), R(413, 100000000))
verify_larger_simplex(7, 6*R(185, 1000000), R(1, 300000),
                     R(2453083903396328866534506888811, 2112379981942782207110676480000000),
                     R(399, 100000000))
