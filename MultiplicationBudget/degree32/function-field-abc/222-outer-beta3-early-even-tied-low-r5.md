# 222. Original low R5 closes the slow tied cone below e=2/3

On the 221 chart with 0<e≤2/3 and 2e/3≤γ<e, the original
R5 equation forces v(J)>3+2e−2γ. Hence for 0<e<2/3 the
required nonzero 221 residual is impossible. At e=2/3
the 214 critical residue equations persist, now for γ≥2e/3
when combined with 216; the critical cone is not excluded.

Here p=d4, r=d8, b=d12 are the exact quartic-class
parameters, not their residues. As shown in 221,
v(m), v(T17)>3+2e−γ. The exact difference
T17−3(d7−pY3/4), after rewriting in m, has constant
term of order at least 3+2e and other coefficients integral.
The replay checks these bounds at e=0 and e=2/3. Thus
replacing d3 by 3Y3/8 and d7 by pY3/4 is valid modulo
orders strictly greater than 3+2e−2γ, without setting the
positive-order p itself to zero.

The q,t-independent exact row is R5−(Y3−2d3)R8=0
(173). In this row compute the single class-3 linearization
over the full quartic divisor D=x¹²+p x⁸+r x⁴+b:
Q,R0=divrem(x³²,D). The linearized row is the coefficient
of x⁵ in rem(Y3 x²⁹−(d3 x⁹+d7 x⁵+d11 x)Q,D),
minus (Y3−2d3)[x⁸]R0. Errors have order at least 3+2e.
Indeed the coefficient of x⁵ has deficit class 3 mod 4
and the monic remainder map is polynomial and respects
that grading. Two class-2 inputs with any odd input give
order at least 3+2e; one class-2 input can contribute with
a single odd input only if that odd input is in class 1,
whose order is at least 3+e by 208. Three odd inputs already
have order at least nine. Positive frozen class-zero data
have order at least four; the next direct frozen class-3
forcing has order seven. For the product with R8, R8 has
deficit class 0, so non-quartic terms also increase the
total order to at least 3+2e. Since e≤2/3, the same
error bound covers the frozen high-degree terms after
removing the active 9/10 slots.

With the two controlled replacements the exact linearized
row is
`−(8d11−rY3)(4bp+p⁴−6p²r+3r²)/8`.
The second factor is a unit, with residue 3r² because p
vanishes in the residue field and r is a unit. Thus J has
order strictly above 3+2e−2γ as claimed. In 221 this means
res(K)=0. For e<2/3 equation 221 would force θ=0,
contrary to the tie. At e=2/3 it gives
`64 Δ_0/5−5 θ U W=0`, with the original residue W of
d2³/η², together with the support relation of 214.

Run the 222 replay for the exact high and low coefficient
identities. Slower γ<2e/3, other supports, and global parity
are not covered.
