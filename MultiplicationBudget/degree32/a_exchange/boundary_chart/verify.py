"""Read-only replay of the universal upper bound and the 27-point rational witness."""
import json
from pathlib import Path

from flint import fmpq, fmpq_poly, nmod_poly

import contact
from chart import form
from series import Project


DATA = Path(__file__).resolve().parent / 'data'


def hull(points):
    """Convex hull in counterclockwise order, using exact integer arithmetic."""
    def cross(a, b, c):
        return ((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]))

    def chain(sequence):
        result = []
        for point in sequence:
            while len(result) > 1 and cross(result[-2], result[-1], point) <= 0:
                result.pop()
            result.append(point)
        return result[:-1]

    ordered = sorted(set(points))
    return chain(ordered) + chain(reversed(ordered))


def twice_area(points):
    vertices = hull(points)
    return sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(vertices, vertices[1:]+vertices[:1]))


def upper_bound():
    chart_rows, _, depths = form()
    assert depths == [1,3,2,2,3,3]
    kappa = chart_rows[0].context().gen(0)
    for row, coordinate, expected in [(2,1,-2*kappa**2),(0,2,-2*kappa),(1,4,-2*kappa)]:
        assert chart_rows[row].derivative(coordinate).subs({'b':0}) == expected
    model = Project('universal')
    _, rows = model.solve(2)
    assert all(not (terms[0] or terms[1]) for terms in rows)
    assert not (rows[2][2] + 2*rows[1][2]) % model.rel
    supports = [{(int(m[0]-m[2]), int(m[1])) for m in terms[2].to_dict()} for terms in rows[:2]]
    minkowski = [(a+c,b+d) for a,b in supports[0] for c,d in supports[1]]
    doubled_mixed = twice_area(minkowski)-sum(map(twice_area,supports))
    assert doubled_mixed == 64
    assert contact.main() == json.loads((DATA/'base-contact.json').read_text())['orders'] == [True]*4
    print('Universal mixed volume 32, boundary contact at least 5, angular upper bound 27.')


def rational_witness():
    cert = json.loads((DATA/'regular-27.json').read_text())
    model = Project('sample')
    _, rows = model.solve(3)
    f, g = [contact.cleared(model, data[2]) for data in rows[:2]]
    resultant = f.resultant(g,1).to_dict()
    assert all(m[1:] == (0,0) for m in resultant)
    z = fmpq_poly([0,1])
    h = fmpq_poly([fmpq(c) for c in cert['modulus']])
    coefficients = [resultant.get((i,0,0),0) for i in range(1+max(m[0] for m in resultant))]
    raw = fmpq_poly(coefficients)
    assert raw/raw.leading_coefficient() == z**29*h
    assert h.degree()==27 and h.gcd(h.derivative())==1 and h.gcd(z)==1
    assert [(v.degree(),int(n)) for v,n in h.factor()[1]] == [(27,1)]
    angle = fmpq_poly([fmpq(c) for c in cert['L']])
    assert angle.degree()<27 and angle.gcd(h)==1
    gcd, iz, _ = z.xgcd(h)
    assert gcd==1
    iz %= h

    def evaluate(poly):
        # Horner in the second variable. The only inverted element is z=κ.
        values = {}
        for (i,j,k), coefficient in poly.to_dict().items():
            values[int(j)] = values.get(int(j),fmpq_poly([])) + (z**int(i)*iz**int(k)*coefficient)%h
        total = fmpq_poly([])
        for j in reversed(range(1+max(values,default=-1))):
            total = (total*angle+values.get(j,0))%h
        return total

    assert not evaluate(f) and not evaluate(g)
    determinant = (evaluate(f.derivative(0))*evaluate(g.derivative(1))
                   -evaluate(f.derivative(1))*evaluate(g.derivative(0)))%h
    assert determinant.gcd(h)==1
    assert not (rows[2][2]+2*rows[1][2])%model.rel
    fifth = evaluate(rows[2][3]+2*rows[1][3])*(-iz**4/2)%h
    assert fifth == fmpq_poly([fmpq(c) for c in cert['R5']])
    print('27 nonzero rational-algebra roots, both equations zero, full angular Jacobian a unit.')
    return h,fifth


def modular_comparison(h,fifth):
    data=json.loads((DATA/'modular-places.json').read_text());p=data['prime']
    def reduce_poly(poly):
        return nmod_poly([int(q.numerator)*pow(int(q.denominator),-1,p)%p for q in poly],p)
    h5, r5 = reduce_poly(h),reduce_poly(fifth)
    s = nmod_poly([0,1],p)
    places=data['places']
    assert [x['degree_s'] for x in places]==[2,12,13]
    moduli=[]
    for item in places:
        modulus=nmod_poly(item['s_factor'],p);k=nmod_poly(item['K_over_z2'],p)
        assert [(f.degree(),int(n)) for f,n in modulus.factor()[1]]==[(item['degree_s'],1)]
        assert all(modulus.gcd(old)==1 for old in moduli);moduli.append(modulus)
        assert not h5.compose_mod(k,modulus)
        assert r5.compose_mod(k,modulus)==s
    print('Finite R5 limits and kappa match distinct comparison places of degrees 2, 12 and 13 over F65521.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O; the verifier uses assertions.')
    upper_bound()
    modular_comparison(*rational_witness())
    print('PASS')
