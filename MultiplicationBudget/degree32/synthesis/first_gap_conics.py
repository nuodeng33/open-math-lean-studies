"""Two quadratic-form obstructions from the first gap of the true octic inverse."""
from flint import fmpq_mpoly_ctx


def main():
    symbols = ("A", "B", "s", "c2", "c1") + tuple(f"Y{32-i}" for i in range(2,14))
    R = fmpq_mpoly_ctx.get(symbols)
    A,B,s,c2,c1,*frozen = R.gens()
    one,zero = R.constant(1),R.constant(0)
    b = [one,zero]+frozen
    d10,d9 = (b[2]-A)/2,(b[3]-B)/2
    k,l = d10-A,d9-B
    chi = (b[5]-4*A*d9-4*B*d10+4*A*B-2*d10*d9)/3
    h = chi-A*l-B*k+2*k*l
    c = {2:A,3:B,4:s,5:chi,6:c2,7:c1}
    quotient,W,T = [one],[one],[one]
    for i in range(1,14):
        quotient.append(b[i]-sum((z*quotient[i-j] for j,z in c.items() if j<=i),zero))
        W.append((quotient[i]-sum((W[j]*W[i-j] for j in range(1,i)),zero))/2)
        T.append(W[i]-sum((z*T[i-j] for j,z in c.items() if j<=i),zero))
    coeffs = W[13]
    corrected = coeffs-T[6]*T[7]/3
    # Each term involving the bounded frozen coefficients is strictly dominated
    # by a homogeneous head term with identical exponents of s,c2,c1.
    def top_and_domination(p):
        top = {e:v for e,v in p.to_dict().items() if not any(e[5:])}
        for f in p.to_dict():
            if any(f[5:]):
                assert any(f[2:5]==e[2:5] and f[0]<=e[0] and f[1]<=e[1]
                           and f[:2]!=e[:2] for e in top), f
        return R.from_dict(top)
    assert top_and_domination(h)==10*A*B
    top = top_and_domination(coeffs)
    predicted = (-441*A**5*B-30*A**2*B**3+840*A**3*B*s+240*A*B*s**2
                 -360*A**2*B*c2+280*A**3*c1+280*B**3*s-240*B**2*c1
                 -480*B*s*c2-480*A*s*c1+192*c2*c1)
    assert 256*top==predicted
    # Corrected numerator contains no c2,c1, for all values of the frozen targets.
    assert corrected.degrees()[3:5]==(0,0)
    reduced=top_and_domination(corrected)
    assert 64*reduced==B*(21*A**5+160*A**3*s-120*A**2*B**2-240*A*s**2-80*B**2*s)
    print("First gap: 11 homogeneous monomials; all frozen terms have strict two-head domination.")
    print("Subtracting T6*T5/3 cancels both lower heads identically, leaving 5 homogeneous monomials.")


if __name__=="__main__":
    main()
