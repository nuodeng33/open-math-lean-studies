# O8 — the mixed ray at length six and diversity \(9/10\)

**Theorem.** In the width-one logistic update with \(L=6\),
\(\varepsilon=9/10\) and an absolutely continuous initial law, the
event of infinitely many readout sign changes and convergence to
\((0,u_*)\) with \(u_*=\rho(21,-1,-3)\), \(\rho>0\), has probability
zero. Use any fixed positive step satisfying the small-step
hypotheses of [the alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md),
including \(\eta\le1/(512\cdot13^3)\).

The mixed gate with negative label has a **negative** slope on
mask \(01\). This makes that mask impossible at late negative
readouts. A second linear functional then rules out two more
masks at negative readouts. The volume estimate in
[the persistent-ray argument, §4](L56-PERSISTENT-RAYS.md) suffices
for the resulting two choices per pair.

## 1. The ray and the ratios

Use \(x_{pc}=(1,p,c)\), \(y_{pc}=\operatorname{sign}(c-p)\),
\(0\le p\le6\), \(1\le c\le6\), \(p\ne c\). The two tied inputs are
\(P=(1,3,6)\) of positive label and \(Z=(1,6,5)\) of negative label.
Write \(U=P\cdot u,\ V=Z\cdot u\). In a mask \(pz\) the two bits
indicate \(U>0,V>0\), respectively. All other gates have fixed signs
on a tail. We work off the null sets of the alternation theorem and
[finite-time absolute continuity](ZERO-DIVERSITY-FINITE-DECISION.md),
so in particular readout signs alternate strictly and there are no
finite-time gate ties.

Put \(s=1/240\). The half-weights \(\omega_{pc}/2\) are \(5s\) on
\(c=6\) and \(3s\) elsewhere. Summing the signed inputs with these
half-weights over \(p+3c<21\) gives \(s(18,-117,165)=s(75P-57Z)\).
Thus on a late tail
\[
 h_{pz}=s[(75+5p)P-(57+3z)Z],\qquad
 H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+=h_{pz}\cdot u.
\]
For \(K=47P-219Z=(-172,-1173,-813)\), the projections are

| Mask | \(P\cdot h_{pz}/s\) | \(Z\cdot h_{pz}/s\) | \(K\cdot h_{pz}/s\) |
|---|---:|---:|---:|
| 00 | 657 | 141 | 0 |
| 01 | 510 | −45 | 33825 |
| 10 | 887 | 386 | −42845 |
| 11 | 740 | 200 | −9020 |

Write \(a_i\) for the actual readout at time \(i\). The exact update
at \((a,u)=(a_i,u_i)\) on this tail is
\[
 \begin{split}
 d_{ij}&=\int_0^1
 \frac{\exp(t y_j a[u\cdot x_j]_+)}
 {(1+\exp(t y_j a[u\cdot x_j]_+))^2}\,dt,\\
 v_i&=\sum_j\omega_j[u\cdot x_j]_+ d_{ij} x_j,\qquad
 q_i=\eta\sum_j\omega_j[u\cdot x_j]_+^2 d_{ij}-1,\\
 u_{i+1}&=u+\eta a h_{pz}-\eta a^2 v_i,\qquad
 a_{i+1}=-q_i a+\eta H(u).
 \end{split}
\]
This follows by integrating the scalar sigmoid derivative. The
vectors \(v_i\) are bounded. They have strictly positive products
with \(P,Z\) and strictly negative product with \(K\), since there
are strictly active inputs and the first coordinate of each input
is one. In particular the quadratic corrections to \(U,V\) are
always negative.

Set \(B=13,\ q=\lim q_i=Q_\infty-1,\ \kappa=1-q\). We have
\(1/9216<q<1\) by the alternation theorem. Pair successive readouts
\(A,-C,A_+,-C_+,\ldots\) with all magnitudes positive. Call the
positive state the start and the negative state the middle. For
a start at \(i\), put \(r=C/A,\ t=A_+/C\). Then
\[
 r=q_i-\eta H(u_i)/A,\qquad t=q_{i+1}+\eta H(u_{i+1})/C.     \tag{1}
\]

For clarity, let \(R_i=|a_{i+1}/a_i|\) at every late time.
Eliminating \(H\) gives
\[
 R_i(1-q_{i+1}+R_{i+1})=q_i+\delta_i,\qquad
 \delta_i=\eta[H(u_{i+1})-H(u_i)]/a_i .
\]
The \(B\)-Lipschitz bound on \(H\) and
\(\|u_{i+1}-u_i\|\le\eta B|a_i|\) give
\(|\delta_i|\le\eta^2 B^2<10^{-8}\). The recurrence bounds the ratios
above because \(1-q_{i+1}\to\kappa>0\), then away from zero since
\(q>1/9216\). Their lower and upper limits \(l,h\) obey
\(h(\kappa+l)\le q+10^{-8}\) and \(l(\kappa+h)\ge q-10^{-8}\).
Thus \(h-l\le 2\cdot10^{-8}/\kappa\), and using
\((x-q)(1+x)=x(\kappa+x)-q\) at \(l,h\) gives
\[
 \limsup_i |R_i-q|\le 10^{-8}(1+2/\kappa).                  \tag{2}
\]

## 2. Late positive readouts have \(U<0\)

Suppose \(U>0\) at a late start. Both \(U,V\) increase on its
positive step, by the last two rows of the table. The middle is
\(1z'\) with \(z'\ge z\). Whenever \(r\le1-\delta\) for a fixed
\(\delta>0\), the displacement between starts is
\[
 u_{i+2}-u_i
 =\eta[(A-C)h_{1z}+3sC(z'-z)Z]+O(A^2).
\]
Both \(U,V\) increase over the pair. So does \(H\), since the
joining segment stays in \(U>0\) and the possible gradients
\(h_{10},h_{11}\) have positive products with \(Z\), themselves
and one another. Indeed \(h_{10}=h_{11}+3sZ\).

If \(\kappa\ge0.01\), (2) bounds \(r\) away from one on the low
side, so this increase would persist, contradicting \(U\to0\).
If \(\kappa<0.01\), a start with \(U>0,\ H\ge0\) gives
\(r\le1-\kappa/2\) by (1). Both inequalities on \(U,H\) persist
and give the same contradiction. Here \(\kappa\) is fixed on the
trajectory.

In this latter range an entry from \(U<0\) to \(U>0\) between
starts requires \(U>0\) at the middle, since the negative step
decreases \(U\). The table and the negative corrections give
\(r<657/740<0.89\). Since \(q>0.99\), (1) gives
\(\eta H(u_i)>0.09 A\) eventually. But the change of \(\eta H\)
over the pair is at most \(\eta^2B^2(A+C)\), so the next start
would have \(U>0,\ H>0\). Thus entry is impossible on a late tail.
If every late start has \(U>0\), then \(H<0\) there, forcing
\(V>0\) as well. Mask \(11\) then holds at every late step,
a null event by [the fixed-mask theorem](ZERO-DIVERSITY-FINITE-DECISION.md).
Hence take \(U<0\) at every late start.

## 3. Every late middle has mask \(11\)

A middle of type \(01\) has \(H<0\), so \(t\le1-\kappa/2\) by (1)
eventually. Its negative step decreases \(U\) and increases \(V\),
since the projection \(-45s\) on \(Z\) gives a positive linear
increment dominating the quadratic error. Thus the following start
is also \(01\). From this middle to the next the displacement is
\[
                \eta(A_+-C)h_{01}+O(C^2).
\]
Consequently \(U\) decreases and \(V\) increases strictly, keeping
mask \(01\) at the next middle. Iteration contradicts the zero
gate limits. This excludes all sufficiently late \(01\) middles.

At a late \(00\) middle one must have \(H>0\). Otherwise
\(t\le1-\kappa/2\) and the next start still has type \(00\). The
displacement to the next middle is \(\eta(A_+-C)h_{00}+O(C^2)\),
so both gates decrease and stay negative. The change in \(H\)
is also strictly negative by taking the product with \(h_{00}\).
This would repeat forever. In both arguments the linear terms
have magnitude at least a fixed positive multiple of \(C\) on
the trajectory.

Now every positive step uses \(00\) or \(01\), and every negative
step uses \(00,10\) or \(11\). The last column of the table gives
\(a_i K\cdot h_{pz}\ge0\) in every case. Since \(K\cdot v_i<0\),
\(K\cdot u_i\) is strictly increasing to \(K\cdot u_*=0\). Thus
\[
                        47U-219V<0                          \tag{3}
\]
at every late step. This excludes a \(10\) middle by its gate
signs. At a \(00\) middle we just proved \(H>0\), which would
give \(V<(75/57)U\) with \(U<0\), again contradicting (3).
Only \(11\) remains at the middles.

## 4. The two remaining pair words

At starts, (3) and \(U<0\) imply \(H<0\) on either possible
mask, since \(V>(47/219)U\). Thus \(r>q_i\). If \(q\ge3/4\),
eventually \(r>0.74\). By the projection table and the negative
quadratic terms,
\[
 V_{i+2}-V_i\le\eta s A(141-200r)<0 .
\]
Since the starting values of \(V\) tend to zero they must be
positive. This forces starts of type \(01\), giving
\[
 U_{i+2}-U_i\le\eta s A(510-740r)<0 .
\]
This is impossible for negative \(U\) tending to zero.

For \(q<3/4\) the only pair words are \((00,11)\) and \((01,11)\).
By (2), \(\limsup |R_i-q|\le9\cdot10^{-8}<0.001 q\).
Choose rational \(d,e\) with \(\limsup R_i<d<1,\ 0<e<q\) and
\(2d^6<e^2\). This is possible near \(d=1.01q,\ e=0.99q\)
since \(2(3/4)^4(1.01)^6<(0.99)^2\).

For each of the three possible masks the analytic extension of a
single step has Jacobian at the endpoint
\[
              \begin{pmatrix}-q&\eta h_{pz}^{\mathsf T}\\
                              \eta h_{pz}&I\end{pmatrix}.
\]
Its absolute determinant is \(q+\eta^2\|h_{pz}\|^2>e\).
Localize to a bounded ball where each extension is injective and
its absolute determinant exceeds \(e\), by the inverse function
theorem. Take a tail in that ball starting at a positive readout
with all later ratios at most \(d\). Rational subballs, rational
bounds and integer tail starts give a countable localization.

After \(2n\) steps the readout is \(O(d^{2n})\), and so is the
distance of the hidden vector to the fixed limiting line by
summing \(\|\Delta u_i\|\le\eta B |a_i|\) over the future.
The constants are uniform on the localization. The terminal
volume in four dimensions is therefore \(O(d^{6n})\), from
the scalar and the two hidden coordinates perpendicular to the
line. For each fixed word, injectivity and change of variables
cost at most \(e^{-2n}\) in pulling this volume back. There are
at most \(2^n\) words. The resulting bound
\(O((2d^6/e^2)^n)\) tends to zero. Finite-time absolute
continuity and the countable union finish the proof.

This exclusion concerns only the displayed ray and diversity.
It does not classify the other length-six multiple ties.
