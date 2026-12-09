# 232. The original low odd rows exclude the strong-q ridge

In corrected 207 (active early even, later odd, p residue
zero, r and J0 units), over the generic frozen base of
213, no strictly faster-q place exists when γ≥2−e.
This closes the equality that survived 229. Neither weaker
q poles nor global parity are covered.

Indeed 229 restricts such a place to 0<e<2/3 and
f=v(d2)=(2+e)/4. Use 230's corrections K7=d7−pY3/4,
K9=d9−d6Y3/8; they have orders 3+2f and 3+3f.
Also m=8d3−3Y3 has order 5−f. In the exact low divisor
use a=d2, l=d6, i=d10 and retain the exact quartic part
D=x¹²+p x⁸+r x⁴+b. Separate the even perturbation
E=a x¹⁰+l x⁶+i x² from the odd perturbations
H=d3 x⁹+d7 x⁵+d11 x and T=d5 x⁷+d9 x³.
Put J=8d11−rY3. The high27 identity gives
d5=aY3/4 up to order ≥5, because v(a m)=5.
Thus the odd baseline, including all exact quartic values,
is H0=Y3(3x⁹+2p x⁵+r x)/8,
T0=Y3(2a x⁷+l x³)/8.

First use R5−(Y3−2d3)R8=0 through order 3+2e.
The baseline linear odd term at E degree zero vanishes
identically for every p,r,b, not just after specialization.
The J coefficient from that term is
−(4bp+p⁴−6p²r+3r²)/8, a unit. Contributions of m and K7
there are strictly higher than 3+2e. The coefficient
Y3−2d3 differs from Y3/4 by a term of order v(m)>3+2e.
Here the only other terms through 3+2e are the two-E terms
of H0 and Y3 forcing, and the one-E term of T0. Indeed the
deficit class is 3 mod 4; at least three odd inputs have
order ≥9, and all terms with further even perturbations
are higher by their positive orders. Any frozen slot other
than Y3 contributing to this odd correction has order ≥5
after accounting for its deficit class (for example Y2
must be multiplied by an odd input). Extra terms involving
J times E have the wrong class; J E² is higher since
v(J)>3 initially. This also shows before computing the
residue that v(J)≥3+2e.

At the required order specialize p,r,b and E only to their
leading values: p=0,r=−3z²,b=−9z³/2 and E=l(x⁶−3z x²),
with z=res(2b/(3r)). The exact monic division replay gives
the R5 second-order correction (81/16)Y3 l² z³
against the J term −(27/8)J z⁴. Consequently
`res(J/(Y3 l²))=3/(2z)`.

Now use the exact original equation R11=0 to order 3+3e.
For the full quartic D, the entire first-E baseline
combination from H0, T0 and Y3 forcing vanishes identically.
That identity is checked before specializing any quartic
parameter, so arbitrary higher-order changes to p,r,b
cannot affect it. The m and K7 corrections must each
gain at least e to enter deficit class 1, giving orders
above 3+3e: 5−f+e>3+3e and 3+2f+e>3+3e.
The K9 correction is above 3+3e on its own, as is the
error in d5. All other frozen contributions or three-odd
products are above that order. Higher even terms are also
above: class 1 uses odd E degrees with H0, and even E
degrees with T0 (already of order ≥3+e).

The leading remaining terms are therefore the cubic-E
baseline (and the two-E correction with T0), together
with the one-E response of J. The replay computes them
by repeated monic division over the quartic D, at residue
and with J/(Y3 l²)=3/(2z) as just forced. In R11 their
sum is exactly −Y3 l³ at the leading order 3+3e. Both
factors have nonzero initials, contradicting R11=0.
No rooting of a scale or extension of the residue field
is used. Together with 229 this excludes the entire stated
strong-q cone.

Run the 232 replay for the two universal baseline
cancellations and the specialized second- and third-order
remainder coefficients.
