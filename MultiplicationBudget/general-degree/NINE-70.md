# Two real parallel layers give every polynomial of degree 70 in nine products

**Theorem.** One real wiring with nine nonscalar products can
evaluate every real polynomial of exact degree 70, with a real
analytic choice of weights. Its monic coefficient map has a
submersion at a representation of $X^{70}$. In particular
$$
            70\le d_{\rm ex}(9)\le d_{\mathbb R}(9)
                                     \le d_{\rm alg}(9)=72
$$
by [the algebraic bound](SYNTHESIS.md). No density claim at
71 or 72 is used. The proof concerns exact evaluation at the
displayed degree, independently of reachability at smaller degrees.

The construction uses the same ten-degree prefix and polarization
as [the eight-product theorem](EIGHT-55.md). Here a second pair
has **unequal** input degrees. The proof gives both a direct
70-variable test and a different calculation that first treats
one whole plane as free, then supplies two genuine real products
in it. This latter step is needed even at a real point of full
output rank. In particular the plane calculation can be used in
a search without conferring any unwarranted real interpretation
on intermediate solutions.

## 1. A direct program

Use $[i:j]_V$ for a linear combination with parameters
$z_i,\ldots,z_{j-1}$ in list order. The first four products are
**exactly** those of [EIGHT-55 §2](EIGHT-55.md#2-the-eight-products-and-all-55-coordinates),
including its first seven parameters. Use
$$
 S=X^2,\quad Q=X^4+tX^3,\quad R=X^5+aX^3,\quad
 W=(R,Q,S,X),\quad V=(H,W).
$$
Here H is the reduced monic degree-ten register. For $\deg f\le10$
let $\pi f$ subtract the current coefficients at $10,5,4,2,1$
times the corresponding monic polynomials in V, in order. The
constant terms in all applications of $\pi$ vanish.

For products five and six use
$$
 \begin{aligned}
 U&=[7:11]_W,\quad R_0=[11:15]_W,\quad R_1=[15:19]_W,\\
 L&=R+[19:22]_{(Q,S,X)},\quad \lambda=z_{22}>0,\\
 B&=H^2+2HU+\pi\big(U^2-R_0^2+\lambda(L^2-R_1^2)\big),\\
 D&=HL+\pi(UL-R_0R_1).
 \end{aligned}                                                     \tag{1}
$$
Indeed the two products
$$
        (H+U\pm\sqrt\lambda L)^2-(R_0\pm\sqrt\lambda R_1)^2
$$
each use the difference-of-squares factorization **before**
evaluation. Their half-sum and their difference divided by
$4\sqrt\lambda$ give precisely B and D after old corrections.
These corrections are free. Neither $H^2$ nor any of the
individual terms on the right of (1) has to be paid for separately.
The degrees of B and D are 20 and 15.

For products seven and eight let $V_2=(D,V)$ and $V_3=(B,V_2)$,
and set
$$
 \begin{aligned}
 A&=B+[23:29]_{V_2}, & F&=z_{29}D+[30:35]_V,\\
 C&=D+[35:40]_V, & J&=(1-z_{29})H+[40:44]_W,\quad \theta=z_{44}>0,\\
 P&=AC+\theta FJ, & E&=AJ+FC .
 \end{aligned}                                                     \tag{2}
$$
Take the sum and difference of
$(A+\sqrt\theta F)(C+\sqrt\theta J)$ and
$(A-\sqrt\theta F)(C-\sqrt\theta J)$, scaled by $1/2$ and
$1/(2\sqrt\theta)$ respectively. P is monic of degree 35.
E is monic of degree 30 because its leading coefficient is
$1-z_{29}+z_{29}$. Neither summand has higher degree in E.
This polarization works at any unequal heads $a>b$ when the
corrections have degrees at most $a-h,b-h$ for a common drop
$h>0$ and their coefficients at those two positions sum to
one. It gives pivots $a+b,a+b-h$. Conversely normalize two
products with these heads to be monic, take means of the
corresponding factors, and use their half-differences. When
the two factor differences respect those degree bounds and
the product difference has degree $a+b-h$, divide both
half-differences by their nonzero sum of leading coefficients
and take its square as $\theta$. The span is unchanged.

Finally take $V_4=(E,V_3)$ and form the ninth product and readout
$$
  M=P+[45:53]_{V_4},\qquad N=E+[53:60]_{V_3},\qquad
  \mathcal Y=(M+N)(M-N)+[60:70]_{(P,V_4,1)} .                       \tag{3}
$$
The entire output is monic of degree 70. Its other 70
coefficients in ascending order form $\Phi(z)$. The pivot
history including X is $1,2,4,5,10,(20,15),(35,30),70$.

## 2. Integer proof of a regular monomial

Run `python -B nine70.py` with Python 3.10 or later.
[The program](nine70.py) uses [the dyadic checker](dyadic_chart.py)
with the interval and forward derivative rules proved in
[EIGHT-55 §3](EIGHT-55.md#3-an-integer-certificate-on-2).
The starting integers are in units of $10^{-17}$. Round down
to the $2^{-224}$ grid and take three dyadic Newton proposals.
The check itself is independent of their accuracy. The
[replay](nine70-replay.txt) certifies for the resulting center z,
a fixed matrix A and the closed maximum-norm box of radius $2^{-40}$
about z,
$$
 \begin{gathered}
 \inf_{\rm box}\min(\lambda,\theta)>1/256,\qquad
 \|A\|_\infty<2^{13},\qquad \|A\Phi(z)\|_\infty<2^{-150},\\
 \sup_{w\in{\rm box}}\|I-A\,d\Phi(w)\|_\infty<1/4 .
 \end{gathered}
$$
For $\|y\|_\infty\le2^{-54}$ the displacement bound for the
contraction $w\mapsto w-A(\Phi(w)-y)$ from z is at most
$2^{-150}+2^{-41}+2^{-42}<2^{-40}$. Hence it has a fixed point
in the interior and both A and the coefficient Jacobian are
invertible. This proves the theorem by the same analytic scaling
as [EIGHT-55 §5](EIGHT-55.md#5-all-real-targets-of-exact-degree-55),
using 70 and $2^{-54}$. No complex program or extrapolation of
a rank test at an unrelated output is required.

## 3. Independent recovery by first freeing a plane

Here is the alternative derivation. It explains the role of the
choice of real state. Use H with the five free coefficients of
[EIGHT-55 §4](EIGHT-55.md#4-independent-check-through-a-real-factorization),
retaining its discriminant test $\Delta>0$. The product space
modulo the current registers has a basis
$$
 H^2,\ HR,\ HQ,\ HS,\ HX,\ X^9,\ X^8,\ X^7,\ X^6,\ X^3 .
$$
The first five leading degrees exceed ten and are distinct.
After reduction by V all remaining products have only the five
lower rows shown, and $RQ,Q^2,RS,RX,SX$ span them by their
respective leading degrees. Thus a general plane with the indicated
pivots can be written in **sixteen free coordinates** as
$$
 \begin{aligned}
 Z&=(HQ,HS,HX,X^9,X^8,X^7,X^6,X^3),\\
 B&=H^2+[7:15]_Z,\qquad D=HR+[15:23]_Z .
 \end{aligned}                                                     \tag{4}
$$
Use (2) and (3) unchanged. The lower powers in Z are coefficient
coordinates only. In particular (4) is at first a relaxation.

For each of two separate values of $\mu$ set
$$
 u_\mu=\tfrac12\big(\mu R+[7:10]_{(Q,S,X)}
                            +\mu[15:18]_{(Q,S,X)}\big).
$$
Add five unknowns, four coefficients of $v_\mu$ in W and $\mu$
itself. With $Z_0=(X^9,X^8,X^7,X^6,X^3)$ impose the five rows
$$
     \pi\big(u_\mu^2-v_\mu^2-[10:15]_{Z_0}
                              -\mu[18:23]_{Z_0}\big)=0 .           \tag{5}
$$
A solution gives $(H+u_\mu+v_\mu)(H+u_\mu-v_\mu)$ congruent
to $B+\mu D$ modulo V. Two distinct real values therefore
recover B and D with two products. Conversely every product
direction with monic degree-20 head in this plane is of this
form, since the five high coefficients determine the mean
and the half-difference is lower. This test is also valid with
zero half-difference. At a reflection-invariant plane with
B even, D odd and the old space invariant, one nonzero real
$\mu$ supplies $-\mu$ as well. In the interval check **both**
lifts vary independently, so the conclusion applies off the
symmetric locus too.

## 4. Second certificate with the splitting equations included

Run `python -B nine70_arb.py` with python-flint and assertions
enabled. This [independent implementation](nine70_arb.py)
uses the [exact dyadic input](nine70_center.json) and 260-bit
Arb arithmetic. Its 80 rows are the lower 70 coefficients of
(3) using (4), followed by the two sets of five rows (5).
The last two groups of variables are in coefficient order
$(R,Q,S,X,\mu)$, beginning at indices 70 and 75.

An independent rational calculation evaluates the two full
products for (5) and extracts every Jacobian entry by interpolation
at offsets 0 through 16. This degree bound follows directly:
B and D have total parameter degree at most three, A and F
at most four, C at most three, J at most two, P and E at most
seven, M and N at most eight. Each splitting remainder has
smaller degree, even after subtracting the five old pivots.

The [second replay](nine70-arb-replay.txt) verifies $\Delta>14$,
$\theta>3/2$ and $\mu_1<-1/8<1/8<\mu_2$ throughout a box of
radius $2^{-29}$. The inverse norm, center correction and
derivative defect are bounded respectively by $6656,2^{-35},1/2$.
Thus the contraction applies to target coefficients of norm at
most $2^{-43}$ with the ten extra targets zero, since
$$
              2^{-35}+6656\cdot 2^{-43}+2^{-30}<2^{-29}.
$$
All the real factor choices are legal on the box.

This calculation also gives a local justification for postponing
the first split in this example. The full augmented Jacobian
is block triangular with the 70-row relaxed chart above two
five-row split blocks. Invertibility implies that all three
diagonal blocks are invertible. Thus the plane and the two
real factorizations persist together under small perturbations.
There is no assertion that every plane over every other target
splits. Both verifications are computer-assisted classical proofs,
without an end-to-end Lean claim.
