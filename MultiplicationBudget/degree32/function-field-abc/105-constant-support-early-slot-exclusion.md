# 105. Exclusion of the earlier seventh slot at bounded pure constant support

Continue 104 with p=r=q=t=0 in the residue field, but allow
D7 with order w strictly between 0 and 5 in units of ord(η).
The omitted odd inputs are O(η³), so only 3≤w<5 is at issue.
The first initial low11 row forces D3 to have higher order
than D7 if either is earlier than 5. Work in a scale extension
with b=1 (only emptiness is being tested). Write u_early for
the unscaled seventh coordinate and ε=η⁵/u_early, of positive
order δ=5−w≤2. Use actual integral class-zero coordinates
p,r,q,t with zero residues in the following order estimates.

The two class-three columns in low11, low7, low3, high23,
high19 and high15 are linear at the orders being used. All
higher class-three monomials have grade strictly above 5:
there is one even grade-2 vector, one odd grade-3 vector and
the earlier odd class-three vector of grade w; the latter
can only occur in a nonlinear class-three monomial at grade
at least w+4 (quadratic mixed terms of grades 2 and 3 are
the usual grade 5). The exact class-zero coefficients are
kept, not replaced with their centers until taking residues.
The normalized even and odd class-1 coordinates include
the exact frozen inputs, so unknown higher digits are not
dropped when studying high17 and high18.

Use low11 to eliminate D3. Write B_j for each eliminated
coefficient of D7, using cross multiplication by the unit
coefficient of D3 in low11 (residue 2b). Then each remaining
such equation has the form
   B_j + ε E_j + o(ε) = 0,
where E_j has the exact grade-five bounded residual. At the
center the Jacobian of (B_L7,B_H23,B_H19) in (r,q,t) is
diag(-12b²,20b,6b). Its unique formal zero with p near zero
has, modulo p⁴,
   r=-p², q=0, t=5p².
(The certificate substitutes these three series and checks
the polynomial identities to degree 3.) Consequently an
actual valued solution satisfies these series up to
O(p⁴)+O(ε): this follows by subtracting the equations of the
formal zero, whose difference matrix has the same invertible
residue. One may pass to the completed valuation ring for
the formal series; this does not affect existence.

The eliminated high15 has zero linear jet and is 80bp³
modulo p⁴ on the formal zero. Its inhomogeneous residual
has zero value at the center. It follows that
   80bp³ + O(p⁴) + o(ε) = 0,
so p³=o(ε). Indeed, if ord(p³)≤ord(ε), the first term
would have strictly lower order than both remainders.
The zero linear jet ensures that perturbing by O(ε) in
(r,q,t) contributes only o(ε). In particular q=O(ε)
and T=t−5p²=O(ε).

Now the eliminated low3 has zero linear jet and vanishes
modulo p³ on the formal zero, and p³=o(ε). Its grade-five residual,
after eliminating D3 and multiplying by 2b, is
−8b²(J0·l+i·k) at the center. Thus J0·l+i·k=0 in the
residue. For high23 the non-ε-leading contribution is
20bq+o(ε): along the formal zero B is zero, and its other
linearized derivatives tend to zero. Its residual is
−4J0 i, so Q=res(q/ε)=J0 i/(5b) is nonzero. Here the first
odd and even computations give νρ=2bJ0 and ρ=2bi, hence
both J0 and i are nonzero; these are the unshifted residues.

Finally high17/η³ and high18/η² are, up to o(ε),
   −2J0 q + 3k T,       −2i q + 3l T.
For the class-zero coefficients this follows from the exact
high rows: their value at the approximate formal zero is
O(p⁴) plus a possible O(p³) term, hence o(ε), and the two
remaining first derivatives are the displayed ones. For
omitted grades, a D7-even mixed term can matter only for
high17 at w=3 (its relative grade is w−1, while δ=5−w);
at the center its coefficient is exactly zero, as checked
by the full original CDD' coefficient recursion. The D3
part has higher order. For high18 no intermediate grade-4
term occurs (two class-two vectors have class zero), and
all grade ≥6 terms are o(ε). No other mixed term can
contribute in these windows by the congruence of coefficient
slots modulo 4.

Divide by ε and take residues, writing T0=res(T/ε). The
two equations then give
   3k T0=2J0 Q,       3l T0=2i Q.
Multiply the first by i and the second by J0 and add.
The equation from low3 makes the sum on the left zero,
whereas the right is 4iJ0 Q≠0. Contradiction.

Thus under the bounded hypotheses of 104 the early-slot
exception is empty, including w=3, and the entire bounded
p=r=0 support contributes evenly. This is an exact
valuation/characteristic-zero certificate; it says nothing
about unbounded q,t or other resonant charts.
