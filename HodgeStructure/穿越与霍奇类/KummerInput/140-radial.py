"""The radial contraction law for arbitrary 16-letter auxiliary data.
Only exact arithmetic. Run adjacent to ../SpinGain/sg_exterior.py.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'SpinGain'))
from sg_exterior import EPS, F, OMEGA, ONE, P, lower, mul, scale, sumof

if not __debug__:
    raise RuntimeError("Keep assertions on.")

def pairing(a, b):
    return sum(x*b.get(k, 0) for k, x in a.items())

E = [ONE]
for j in range(1, 5):
    E.append(scale(F(-1, 4*j), mul(E[-1], OMEGA)))
for j, e in enumerate(E):
    # Comparing all coordinates separately, independent of the other input.
    z = sumof(*(lower(p, mul(p, e)) for p in P))
    assert z == scale(64-4*j*j, e)
    if j:
        z = sumof(*(scale(s, mul(p, mul(p, E[j-1]))) for p,s in zip(P, EPS)))
        assert z == scale(-8*j, e)
print("PASS eight contractions on five complete radial forms")

def moments(co):
    return [pairing(r, co) for r in E]

def evaluate(a, x):
    t = [v*x**j for j,v in enumerate(a)]
    A = sum(t)
    M = sum(j*v for j,v in enumerate(t))
    S = sum(j*j*v for j,v in enumerate(t))
    mu, second = M/A, S/A
    var = second-mu**2
    assert A>0 and 0<mu<4 and 0<var<16-mu**2
    value = 36*var**2/(mu*(16-second)*(5+F(9,4)*mu))
    assert value == 144*(A*S-M*M)**2/(A*M*(16*A-S)*(20*A+9*M))
    return mu, var, value

coherent = sumof(*(scale(c, e) for c, e in zip(
    [F(1),F(2,7),F(2,21),F(4,105),F(2,105)],E)))
a = moments(coherent)
assert a == [1,8,30,60,F(105,2)], a
point = F(208094882,10**9)
_, _, q2 = evaluate(a, point)
assert F(514100188329,10**12)**2 < q2 < F(514100188330,10**12)**2
print("PASS original C above 0.514100188329")

def add(*poly):
    outs=[F(0)]*max(map(len,poly))
    for p in poly:
        for j,t in enumerate(p):
            outs[j]+=t
    return outs

def prod(*poly):
    a=[1]
    for h in poly:
        b=[F(0)]*(len(a)+len(h)-1)
        for i,t in enumerate(a):
            for j,v in enumerate(h):
                b[i+j]+=t*v
        a=b
    return a

def proof(upper, x, q):
    # A multiplied by 1+y, with u=upper/(1+y).
    B=[[val*x**j*(1 if j==0 or j==4 else upper),
        val*x**j*(1 if j==0 or j==4 else 0)] for j,val in enumerate(a)]
    A,M,S,T,U=[add(*(prod(p,[weights[j]])for j,p in enumerate(B)))for weights in (
        [1]*5,range(5),[j*j for j in range(5)],[16-j*j for j in range(5)],
        [20+9*j for j in range(5)])]
    D=add(prod(A,S),prod([-1],M,M))
    c=add(prod([144],D,D), prod([-q*q],A,M,T,U))
    print("upper",upper,"threshold",q,"positive coefficients",sum(t > 0 for t in c))
    assert min(c)>0

proof(F(2,9),F(3,10),F(1))
proof(F(1,4),F(3,10),F(95,100))
proof(F(1,2),F(13,50),F(694,1000))
proof(F(19,20),F(21,100),F(524,1000))
proof(F(1),point,F(514100188329,10**12))
