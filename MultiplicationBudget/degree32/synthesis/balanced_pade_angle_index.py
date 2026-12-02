"""Check the five even-degree barriers for the finite balanced q=0 angle.

Needs python-flint. All resultants and irreducible factorizations are over Q.
No numerical roots, specialization, or search is used.
"""
from flint import fmpq, fmpq_poly
from balanced_pade_boundary import divide_units, substitute_numerator
from balanced_pade_high_curve import high_curve, low_rows


def index_barriers():
    gaps, high, curve = high_curve()
    ring = curve.context()
    b, s, u, v, t = ring.gens()
    zero, one = ring.constant(0), ring.constant(1)
    gap13 = gaps[0]
    v_num, v_den = -gap13.subs({3: 0}), gap13.derivative(3)
    gap14 = substitute_numerator(ring, gaps[1], 3, v_num, v_den)
    t_num, t_den = -gap14.subs({4: 0}), gap14.derivative(4)
    assert v_den == u/3 and t_den == -u**3/18
    h, tau = low_rows(ring, ring.gens(), [zero]*4, one/2, one/3)
    d = -h[0]/2
    D = -(tau[9]+tau[7]+tau[6])+5*(u+v)/2
    H = h[3]-h[2]-h[1]+(2*s-2)*d
    # v^3 f_0(+/- u*d/v)/d^2 with w=y^2.
    fp = b*d*v**3+h[1]*u*v**2-(h[2]+d/2)*u**2*v-3*u**3*d/2
    fm = b*d*v**3-h[1]*u*v**2-(h[2]+d/2)*u**2*v+3*u**3*d/2

    special = [f.subs({1: fmpq(-3, 2)}) for f in high]
    vertical = divide_units(special[0].resultant(special[1], 0), [u])
    assert [(f.degrees(), m) for f, m in vertical.factor()[1]] == [
        ((0, 0, 16, 0, 0), 1)]

    tests = [
        ("d=0", d, (27,20), [(2,1),(74,1),(406,1)]),
        ("upper angle coefficient", 3*D**2-8*v**3, (20,15), [(2,2),(52,1),(310,1)]),
        ("lower angle coefficient", b*D**2-4*u**3, (21,18), [(2,1),(2,2),(62,1),(346,1)]),
        ("f2=0", fp, (47,34), [(2,1),(142,1),(682,1)]),
        ("g1=0", D*fm-2*H*u**2*v**2, (55,41), [(2,2),(164,1),(818,1)]),
    ]
    print("s=-3/2 gives an irreducible degree-16 constraint on u.", flush=True)
    for label, condition, bidegree, expected in tests:
        row = substitute_numerator(ring, condition, 3, v_num, v_den)
        row = divide_units(substitute_numerator(ring, row, 4, t_num, t_den), [b,u])
        projection = divide_units(high[0].resultant(row, 0), [u, 2*s+3])
        factors = projection.factor()[1]
        assert len(factors) == 1 and factors[0][1] == 1
        plane = factors[0][0]
        assert plane.degrees() == (0,*bidegree,0,0)
        resultant = curve.resultant(plane, 2)
        data = {e[1]: c for e,c in resultant.to_dict().items()}
        assert resultant.degrees() == (0,max(data),0,0,0)
        poly = fmpq_poly([data.get(i,0) for i in range(max(data)+1)]).numer()
        actual = sorted((p.degree(), int(m)) for p,m in poly.factor()[1])
        assert actual == expected
        print(label, "degree", poly.degree(), "factors", actual, flush=True)


if __name__ == "__main__":
    index_barriers()
