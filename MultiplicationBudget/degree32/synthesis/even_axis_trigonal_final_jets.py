"""Norm of the remaining physical row on each independently certified Hensel packet."""
from functools import reduce
import gzip
import json
from flint import nmod_poly

from even_axis_trigonal import rows
from even_axis_trigonal_third_rur import DATA, PRIME, verify


def packet_norm(extra_row, record, order=8):
    modulus, values = verify(extra_row, record)
    zero, one = modulus*0, modulus**0
    degree = modulus.degree()
    assert 0 < order < PRIME

    def invert(value):
        divisor, multiplier, _ = value.xgcd(modulus)
        assert divisor.degree() == 0
        return multiplier*pow(int(divisor[0]),-1,PRIME) % modulus

    _, _, raw = rows()
    selected = (0,1,2,3,4,extra_row,7,8,9,11-extra_row)
    variables = (0,1,2,4,5,6,8,9,10)
    # Reuse common monomials when multiplying truncated power series.
    powers = [()]+[(i,) for i in range(12)]
    indices = {m:i for i,m in enumerate(powers)}
    factors = {}

    def index(m):
        if m not in indices:
            lower = index(m[:-1])
            indices[m] = len(powers)
            factors[indices[m]] = (lower,indices[m[-1:]])
            powers.append(m)
        return indices[m]

    def compile_poly(f):
        terms = []
        for m,v in f.to_dict().items():
            mon = tuple(i for i,n in enumerate(m) for _ in range(n))
            scalar = int(v.numerator)*pow(int(v.denominator),-1,PRIME) % PRIME
            terms.append((index(mon),scalar))
        return terms

    forms = [compile_poly(raw[i]) for i in selected]
    jacobian = [[compile_poly(raw[i].derivative(j)) for j in variables] for i in selected[:-1]]
    coeff = [[one]]+[[values.get(i,zero)] for i in range(12)]
    for i,(left,right) in factors.items():
        assert i==len(coeff)
        coeff.append([coeff[left][0]*coeff[right][0] % modulus])

    def coefficient(form, precision):
        return sum((coeff[i][precision]*k for i,k in form),zero) % modulus

    lu = [[coefficient(f,0) for f in line] for line in jacobian]
    pivots = []
    for i in range(9):
        j = next(j for j in range(i,9) if lu[j][i].gcd(modulus).degree()==0)
        lu[i], lu[j] = lu[j], lu[i]
        inverse_pivot = invert(lu[i][i])
        pivots.append((j,inverse_pivot))
        for j in range(i+1,9):
            multiplier = lu[j][i]*inverse_pivot % modulus
            lu[j][i] = multiplier
            for k in range(i+1,9):
                lu[j][k] = (lu[j][k]-multiplier*lu[i][k]) % modulus

    def solve(rhs):
        x = list(rhs)
        for i,(j,_) in enumerate(pivots):
            x[i],x[j] = x[j],x[i]
        for i in range(9):
            for j in range(i+1,9):
                x[j] = (x[j]-lu[j][i]*x[i]) % modulus
        for i in range(8,-1,-1):
            rest = sum((lu[i][j]*x[j] for j in range(i+1,9)),zero)
            x[i] = (x[i]-rest)*pivots[i][1] % modulus
        return x

    assert all(not coefficient(f,0) for f in forms[:-1])
    terminal = [coefficient(forms[-1],0)]
    for n in range(1,order+1):
        for block in coeff:
            block.append(zero)
        if n==1:
            coeff[indices[(3,)]][1] = one   # a = 2+u
        for i,(left,right) in factors.items():
            coeff[i][n] = sum((coeff[left][j]*coeff[right][n-j] for j in range(n+1)),zero) % modulus
        changes = solve([-coefficient(f,n) for f in forms[:-1]])
        # A change of order n affects this coefficient by its ordinary
        # differential evaluated at the original point.
        increment = [zero]*len(powers)
        for j,v in zip(variables,changes):
            increment[indices[(j,)]] = v
        for i,(left,right) in factors.items():
            increment[i] = (increment[left]*coeff[right][0]+coeff[left][0]*increment[right]) % modulus
        for i,delta in enumerate(increment):
            coeff[i][n] = (coeff[i][n]+delta) % modulus
        assert all(not coefficient(f,n) for f in forms[:-1])
        terminal.append(coefficient(forms[-1],n))

    norm = [int(modulus.resultant(terminal[0]))]
    log_derivative, traces = [], []
    inverse_constant = invert(terminal[0])
    derivative = modulus.derivative()
    for n in range(1,order+1):
        rest = sum((terminal[i]*log_derivative[n-1-i] for i in range(1,n)),zero)
        next_coeff = (n*terminal[n]-rest)*inverse_constant % modulus
        log_derivative.append(next_coeff)
        traces.append(int((next_coeff*derivative % modulus)[degree-1]))
        norm.append(sum(norm[n-1-i]*traces[i] for i in range(n))*pow(n,-1,PRIME) % PRIME)
    return nmod_poly(norm,PRIME)


def main():
    with gzip.open(DATA,"rt",encoding="ascii") as stream:
        records = json.load(stream)
    expected = ([2600,42144,50869,40432,50290,39001,7501,25990,39767],
                [46467,51067,6738,16751,12318,13245,2946,4750,27355])
    norms = [packet_norm(i,record) for i,record in zip((5,6),records)]
    assert [list(map(int,f.coeffs())) for f in norms] == list(expected)
    ratio = (norms[0]*norms[1].inverse_series_trunc(9)).truncate(9)
    assert int(ratio[1])*pow(int(ratio[0]),-1,PRIME) % PRIME == 59156
    print("Both final-row norms verified through order eight. Ratio logarithmic derivative: 59156.")


if __name__=="__main__":
    main()
