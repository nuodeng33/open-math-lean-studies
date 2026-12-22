"""Test the full 27-variable Jacobian of (17), not just a reduced system.

Input data and univariate quotient arithmetic are reused from ExchangeB.
All differentiation below is performed on the original two polynomials.
"""
import json
from pathlib import Path
import sys

from flint import nmod_poly

EXCHANGE = Path(__file__).resolve().parent.parent / 'ExchangeB'
if __name__ == "__main__" and len(sys.argv) > 1:
    EXCHANGE = Path(sys.argv[1]).resolve(strict=True)
sys.path.insert(0,str(EXCHANGE))
from fixed_roots import Element as K
from fixed_model import PRIME, SAMPLE, HIGH, LOW, equations, mul, add, sub, scale, at, pi, root


def invertible(rows):
    """A full set of unit pivots proves invertibility over the quotient."""
    n = len(rows)
    assert n == 27 and all(len(row) == n for row in rows)
    for j in range(n):
        i = next(i for i in range(j,n) if rows[i][j].unit())
        rows[i], rows[j] = rows[j], rows[i]
        inv = K(1)/rows[j][j]
        assert (rows[j][j]*inv).p.is_one()
        pivot = [x*inv for x in rows[j]]
        for i in range(j+1,n):
            factor = rows[i][j]
            if factor:
                for k in range(j,n):
                    rows[i][k] -= factor*pivot[k]
            assert not rows[i][j]


def check(axis, label, length):
    raw = json.loads((EXCHANGE/f'fixed_{label}.json').read_text(encoding="ascii"))
    modulus, *coords = [nmod_poly(a,PRIME) for a in raw]
    assert modulus.degree() == length and modulus.gcd(modulus.derivative()).is_one()
    K.modulus = modulus
    args = [K(c) for c in coords] + [K(nmod_poly([0,1],PRIME))]
    y = {i:K(v) for i,v in SAMPLE.items()}
    y[32] = K(1)
    equations_at_root, data = equations(axis,y,args)
    assert not any(equations_at_root)
    A,B,_,r,b,lam = args
    D,k,l,h = [data[s] for s in ('D','k','l','h')]
    c = 2*lam - 2*data['mu']/(3*r)
    s = 2*lam - data['mu']/r
    L = {4:K(1),2:k,1:l}
    C = add(D,{0:c})
    tc = root(y,C,K(1)/2)
    m = -tc[axis-4]/r
    z = m/s
    # Recover the original M0 with zero constant directly.
    M = {i:v for i,v in tc.items() if i > 0}
    d = 2*(tc[0]+m)
    f,g,j = pi(sub(M,mul(D,L)),D)
    w = (l*f+k*g-j)/h
    H = add(D,{4:w,2:f-(k-A)*w,1:g-(l-B)*w})
    J = add(L,{0:at(sub(M,mul(H,L)),8)})
    assert all(not v for i,v in sub(M,mul(H,J)).items() if i not in (4,2,1))
    V = scale(s,add(L,{axis:r}))
    p = scale(s*s,add(L,{axis:2*r}))
    eta,phi = -2*s*b,s*s*data['xi']
    residual = add(mul(C,V,V),scale(-eta,mul(D,V)),scale(-1,mul(add(M,V),p)),scale(-phi,M))
    gamma = at(residual,8)
    assert not any(at(sub(residual,scale(gamma,D)),i) for i in LOW)
    high = add(mul(C,M,M),scale(d,mul(D,M)),scale(-2*z,mul(D,H,V)))
    assert all(at(high,i)==y[i] for i in HIGH)

    def plus(*pairs):
        return tuple(add(*items) for items in zip(*pairs,strict=True))
    def times(poly, pair):
        return tuple(mul(poly,item) for item in pair)

    # Partial derivatives with respect to D,H,M0 regarded as independent.
    dD = (add(mul(M,M),scale(d,M),scale(-2*z,mul(H,V))),
          add(mul(V,V),scale(-eta,V),{0:-gamma}))
    dH = (scale(-2*z,mul(D,V)),{})
    dM = (add(scale(2,mul(C,M)),scale(d,D)),add(scale(-1,p),{0:-phi}))
    dV = (scale(-2*z,mul(D,H)),add(scale(2,mul(C,V)),scale(-eta,D),scale(-1,p)))
    dp = ({},scale(-1,add(M,V)))
    # Chain rule for D=H+R, M0=H*J+B_+.
    columns = []
    def insert(pair, powers=(0,)):
        for i in powers:
            columns.append([K(at(pair[0],j-i)) for j in HIGH] +
                           [K(at(pair[1],j-i)) for j in LOW])
    insert(plus(dH,dD,times(J,dM)),(6,5,4,3,2,1))
    insert(times(H,dM),(2,1,0))
    insert(dD,(4,2,1))
    insert(dM,(4,2,1))
    insert((mul(M,M),mul(V,V)))
    insert((mul(D,M),{}))
    insert((scale(-2,mul(D,H,V)),{}))
    insert(dV,(4,2,1))
    insert(dp,(4,2,1))
    insert(({},scale(-1,mul(D,V))))
    insert(({},scale(-1,M)))
    insert(({},scale(-1,D)))
    invertible(columns)
    print(label, length, 'all 27 original rows, full Jacobian invertible')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required.')
    check(1,'x',921)
    check(2,'s',1050)
