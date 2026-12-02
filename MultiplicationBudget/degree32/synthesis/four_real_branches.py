"""Four regular rational preimages of one even target for the 33-parameter B map."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algebra"))
from square_inverse import add, scale, mul


def combination(coeffs, basis):
    assert len(coeffs) == len(basis)
    poly = []
    for a, v in zip(coeffs, basis):
        poly = add(poly, scale(a, v))
    return poly


def evaluate(t):
    one, x, q2 = [1], [0, 1], [0, 0, 1]
    g, a, b, c = t[:4]
    q4 = mul(q2, add(q2, scale(g, x)))
    small = [x,q2,q4]
    q8 = mul(combination((b,a+1,1), small),combination((c,a,1), small))
    medium = small+[q8]
    q12 = mul(add(q8, combination(t[4:7], small)),
              add(q4, combination(t[7:9], small[:2])))
    large = medium+[q12]
    q20 = mul(add(q12, combination(t[9:13], medium)),
              add(q8, combination(t[13:16], small)))
    q32 = mul(add(q20, combination(t[16:21], large)),
              add(q12, combination(t[21:25], medium)))
    return combination(t[25:33], [one]+large+[q20,q32])


def detmod(matrix, p):
    a = [[x%p for x in row] for row in matrix]
    d = 1
    for j in range(len(a)):
        i = next(i for i in range(j,len(a)) if a[i][j])
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        pivot = a[j][j]
        d = d*pivot % p
        for i in range(j+1,len(a)):
            k = a[i][j]*pow(pivot, -1, p) % p
            a[i] = [(v-k*w)%p for v,w in zip(a[i],a[j])]
    return d


def jacobian_columns(t, p):
    # Difference quotient at step p in Z/(p^2) gives the derivative mod p.
    m = p*p
    v = [a.numerator*pow(a.denominator,-1,m)%m for a in t]
    base = evaluate(v)
    cols = []
    for j in range(33):
        w = v[:]
        w[j] += p
        numer = [(b-a)%m for a,b in zip(base,evaluate(w))]
        assert all(x%p==0 for x in numer)
        cols.append([int(x//p)%p for x in numer])
    return cols


def reflected(poly):
    return [a*(-1)**i for i,a in enumerate(poly)]


def main():
    c = [3,6,-6,8,-2,2,3,0,1]
    h = [2,1,-1,0,1]
    v = [-2,0,0,0,0,0,3,0,1]
    d = mul(reflected(c),h)
    dp = mul(reflected(h),v)
    target = mul(c,mul(d,dp))
    assert target == reflected(target)
    assert not any(add(add(dp,scale(-1,d)),scale(-1,add(scale(2,c),[-16,-1,35,0,5]))))
    prefix = "0 1 -4 6 14/5 726/25 -56/25 -3 -1 "
    raw = [
        prefix+"2 1604/25 564/25 56/25 6 18 -4 -18 3012/25 2092/25 68/25 3 -9 -171/25 639/25 6/25 -72 0 20124/25 4884/25 336/25 6 6 1",
        prefix+"-9 -171/25 639/25 6/25 6 18 -4 9 2187/25 1317/25 168/25 3 2 1604/25 564/25 56/25 -72 0 20124/25 4884/25 336/25 6 -4 1",
    ]
    points = [tuple(F(s) for s in row.split()) for row in raw]
    # The g, linear quartic terms and each x input coefficient change sign.
    odd = {0,2,3,4,7,9,13,16,21,26}
    points += [tuple(-v if i in odd else v for i,v in enumerate(t)) for t in points[:]]
    assert len(set(points))==4
    results=[]
    for t in points:
        assert len(t)==33 and evaluate(t)==target
        results.append(detmod(jacobian_columns(t,101),101))
    assert results == [18,36,18,36]
    raw_even = [-1,2,-1,-2,-2,1,0,0,1,-2,0,0,0,-1,2,-2,
                -1,0,-1,-1,1,-2,-2,-1,-1,-2,1,2,2,2,2,-2,1]
    fixed = [F(0 if i in odd else v) for i,v in enumerate(raw_even)]
    cols = jacobian_columns(fixed,101)
    picked = (1,5,6,8,10,11,12,14,15,17,18,19,20,22,25,27,32)
    assert set(picked).isdisjoint(odd)
    assert detmod([[cols[j][i] for i in range(0,33,2)] for j in picked],101) == 27
    print("even fixed-locus rank witness, 17-by-17 minor mod 101: 27")
    print("four distinct rational parameters; four equal exact outputs")
    print("Jacobian determinants mod 101:", results)


if __name__ == "__main__":
    main()
