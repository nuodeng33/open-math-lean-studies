"""Check a common B/C projection, the C plane and its oriented B intersection."""

from fractions import Fraction as Q
import importlib.util
from pathlib import Path


def load_series():
    path = Path(__file__).parent / "inputs" / "five-c" / "verify.py"
    spec = importlib.util.spec_from_file_location("mf25_original_series", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


src = load_series()
add, mul, scale = src.add, src.mul, src.scale
coef, divide = src.coef, src.divide
READ = (10, 9, 7, 6, 5, 3)


def setup(p, five):
    a, b, c4, c2, c1 = five
    chi, k, ell = src.c3_for(p, a, b)
    c = [0, c1, c2, chi, c4, b, a, 0, Q(1)]
    phi0 = src.series_data(p, c)[3]
    slope = src.series_data(p, add(c, [1]))[3] - phi0
    assert slope
    c[0] = -phi0 / slope
    z, v2, v1, phi, m, h = src.series_data(p, c)
    assert phi == 0 and z and h
    l = [0, ell, k, 0, 1]
    return c, l, z, [0, v1, v2], m, h, slope


def data_at(p, data, r):
    c, l, z, eta, mbase, h, _ = data
    m = add(mbase, [r])
    qu = add(scale(z, c), scale(r, l), eta)
    square = scale(1/z, mul(qu, qu))
    target_quo, target_rem = divide(p, c)
    residual = add(target_quo, scale(-1, mul(m, m)), square)
    assert len(residual) <= 9 and coef(residual, 7) == 0
    d6, d5, d3 = [coef(residual, j)-coef(residual, 8)*c[j] for j in (6,5,3)]
    s4 = (l[1]*d6+l[2]*d5-d3)/h
    s2, s1 = d6-(l[2]-c[6])*s4, d5-(l[1]-c[5])*s4
    rm = divide(m,c)[1]
    t6,t5,t3 = [coef(rm,j) for j in (6,5,3)]
    assert not coef(rm,7)
    scalar = s1*t6+s2*t5+s4*(t3-c[6]*t5-c[5]*t6)
    return (d6,d5,d3), (s4,s2,s1), scalar-coef(target_rem,7), rm, target_rem


def c_inverse(p, data):
    c, l, z, eta, mb, _, _ = data
    c0, vp, vm = [data_at(p,data,t)[0] for t in (0,1,-1)]
    d1 = [(x-y)/2 for x,y in zip(vp,vm)]
    d2 = [(x+y)/2-a for x,y,a in zip(vp,vm,c0)]
    det = d1[0]*d2[1]-d1[1]*d2[0]
    assert det
    r = (-c0[0]*d2[1]+c0[1]*d2[0])/det
    r2 = (-d1[0]*c0[1]+d1[1]*c0[0])/det
    _, _, _, rm, rp = data_at(p,data,r)
    assert coef(rm,6)
    beta = coef(rp,6)/coef(rm,6)
    checks = [r2-r*r,c0[2]+r*d1[2]+r2*d2[2],coef(rp,7)]
    checks += [coef(rp,j)-beta*coef(rm,j) for j in (5,3)]
    return checks,r,beta,det


def sample():
    c = list(map(Q,[1,-2,1,2,3,-1,2,0,1]))
    m = list(map(Q,[2,-3,4,2,1,2,-3,0,2,3,1,0,1]))
    m[7] = c[3]+c[6]*m[9]+c[5]*m[10]-2*c[6]*c[5]
    def w(o,a4,a2,a1,a0):
        return add(scale(o,c),[Q(a0),Q(a1),Q(a2),0,Q(a4)])
    u,v,rr = w(3,2,4,-3,0),w(4,3,-1,5,2),w(-2,7,6,-2,1)
    base = mul(c,add(mul(m,m),scale(-1,mul(u,u))))
    target = add(base,mul(c,v),scale(5,m),rr)
    five = [c[i] for i in (6,5,4,2,1)]
    return c,m,u,base,target,five


def main():
    c,m,u,base,p,five = sample()
    data = setup(p,five)
    checks,r,beta,minor = c_inverse(p,data)
    assert data[0] == c and data[2] == 9 and data[-2:] == (-15,-7)
    assert checks == [0]*5 and (r,beta,minor)==(6,5,Q(86,27))
    def delta(t):
        return data_at(p,data,t)[2]
    assert (delta(1)+delta(-1))/2-delta(0) == -2*data[-1]/data[2]
    # Independently move in all three directions of the C plane, holding
    # the other 25 centered-monic target coordinates fixed.
    for y10,y9,db in [(1,0,0),(0,1,0),(0,0,1),(4,-7,3)]:
        shift = add(mul(c,[0,Q(y9),Q(y10)]),scale(db,divide(m,c)[1]))
        # Cancel pivot coordinates 8,4,2,1,0 by free output W.
        shift = add(shift,scale(-coef(shift,8),c))
        for j in (4,2,1,0):
            shift = add(shift,src.mono(j,-coef(shift,j)))
        assert all(i in READ or not a for i,a in enumerate(shift))
        assert coef(shift,7) == c[5]*y10+c[6]*y9
        res,rr,b,_=c_inverse(add(p,shift),data)
        assert res == [0]*5 and (rr,b) == (r,beta+db)
    # Residuals at fixed high coordinates reject a transverse perturbation.
    assert c_inverse(add(p,src.mono(7,1)),data)[0][2] == 1
    # B's common quotient/remainder identity for both orderings, including
    # a genuine nonconstant S and nonzero constant changes of U.
    s = [Q(7),3,-4,0,2]
    for sign in (-1,1):
        for e in (Q(0),Q(-7,3)):
            us = add(scale(sign,u),[e])
            y = add(mul(c,add(mul(m,m),scale(-1,mul(us,us)))),
                    mul(s,add(m,us)),scale(3,c),[5,-1,2,0,-3])
            d = setup(y,five)
            assert d[:5] == data[:5]
            assert data_at(y,d,r)[1:3] == ((2,-4,3),0)
            # C is impossible for this exact same (c,r) prefix.
            assert any(data_at(y,d,r)[0])
    # On the common tail take S constant; signed terms s0*U are in W.
    common = add(base,scale(2,m),scale(3,mul(c,u)),[5,0,2])
    res,_,_,_=c_inverse(common,setup(common,five))
    assert not any(res)
    for sign in (-1,1):
        us = scale(sign,u)
        s0, tail, correction = Q(2), -Q(3,2)*sign, [5,0,2]
        moved = add(us,[tail])
        wr = add(correction,scale(tail*tail,c),scale(-s0,moved))
        y = add(mul(c,add(mul(m,m),scale(-1,mul(moved,moved)))),
                scale(s0,add(m,moved)),wr)
        assert y == common
    print("C inverse: h=-15, sigma=-7, Z=9, quadratic pivot=86/27, r=6, beta=5")
    print("common B quadratic leading coefficient = 14/9; C affine 3-plane verified")
    print("two oriented B tails, C plane, and common intersection verified over Q")


if __name__ == "__main__":
    main()
