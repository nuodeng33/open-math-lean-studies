# 233. The critical tied place is impossible by two coprime low residues

Under the active early-even p0/r-unit, later-odd, unit-J0
hypotheses of 208 and generic frozen base 213, there is no
tied place with a q pole. Section 223 already reduces this
chart to e=2/3 for every γ>0. The remaining critical order
is excluded here by the original low R5, R11 and R7
equations. The result is scoped to that support and rate.

Use a=d2, l=d6, i=d10 and θ=res(t/q³). Set L=res(l/a)
and I=res(i/a). The order-e equations give
L=64/(3θ), I=r/3−2bL/r, and
3θbr²+48b²+36r³=0 at residue. In particular b,r,θ and
4b²+3r³ are all nonzero. Write
A=res(Y2/a³), F=res(Y5/(Y3 a³)); these are intrinsic
order-zero ratios. From the order-five balance of 223,
res(Δ/(Y3 a³))=25θ/64, hence F=7A/8−75θ/128.

On this tied profile, 223 gives S,B0/q of order >5, so
M=v(m)=13/3 and m leads with Δ/(10a). It also gives
v(J),v(T17)≥13/3. In the exact H17/q³ decomposition,
the lower fixed terms all gain γ>0 after using the same
removals as 223. Hence ρ T17=8m modulo order >13/3,
where ρ=t/q³. The exact T17 and B1 checks of 230 extend
to f=2/3: the new replay explicitly removes any terms at
the endpoint, which in B1 are multiples of p and so have
strictly higher order. Since B1=−B0/q>5, this gives the
same corrections res(K7/(Y3 a²))=11/48 and
res(K9/(Y3 a³))=−5/4 as in 230. The normalized m correction
is res(m/(Y3 a²))=5θ/128. In the high27 prefix,
d5−a Y3/4 leads with −Δ/2−a m/4, so its ratio against
Y3 a³ is −105θ/512. All these balances use the original
valued coordinates.

It remains to check the original low rows at critical weight.
The baseline H0=Y3(3x⁹+2p x⁵+r x)/8,
T0=Y3(2a x⁷+l x³)/8 cancels exactly from R5 at zero E order,
from R11 at first E order, and from R7−Y3 R10/4 at
first E order, for the full unnormalized quartic divisor
D=x¹²+p x⁸+r x⁴+b. The latter identity is also replayed
before setting p=0. The active feedback gives v(R10)>2:
the first order-three term of R9 is zero on the tied profile.
Thus Y3 R10/4 does not affect the order-five requirement
from R7=0.

After the exact baseline cancellations, compute the next
terms at residue p=0 by monic division. Factor each even
degree by powers of a and each odd term by Y3. At even
weight one the divisor perturbation is x¹⁰+Lx⁶+Ix²;
at weight three add the frozen Y2 forcing to the target.
The odd divisor has its baseline at weights zero and one,
the m,K7,J corrections at weight two, and d5,K9
corrections at weight three. The frozen Y3,Y5 enter the
odd target at weights zero and three. Here weight j
means order 2j/3 in addition to the base order three
for odd quantities. Higher E degrees, products of three
odd inputs, and remaining frozen slots are above order
five. Low R5 through weight two determines the scaled
J by a unit pivot −3r²/8. No specialization is made in
the baseline linear rows; specialization to residue
occurs only in the next terms.

Then at order five the two residue equations from R11 and
R7−Y3 R10/4 simplify, after substitution of that J and the
two leading support conditions, to the vanishing of
respectively a quartic and cubic in X=b²/r³:
```
P(X)=17280 X^4+36000 X^3+12664 X^2+4302 X+1215
Q(X)=1520 X^3+1016 X^2+1503 X+621.
```
The cleared factors are units, involving only b,r and
4b²+3r³. The replay verifies each polynomial identity
and the nonzero integer resultant
−2529878079429646032568320. Thus there is no common root
over any characteristic-zero residue field. This excludes
the tied critical order, and with 223 closes the specified
tied cone. It does not settle other supports, rate regimes
or global B parity.
