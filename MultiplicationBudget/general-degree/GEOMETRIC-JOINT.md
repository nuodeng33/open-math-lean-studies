# A real three-budget interpolation with the same first five products

All roots below are monic Laurent roots at infinity. The order
notation $O(X^k)$ concerns only the largest exponent. We use the
same-degree real model. Work first with centered monic targets,
in the common input variable.

**Theorem.** For every real prescribed block of degree 44 through
row 18, there are actual outputs $Z,Y,N$ of degrees $32,44,56$
at budgets six, seven and eight with the following properties.

* The three programs have **the very same first five products**.
  The six-product ending is C. The seven-product ending uses
  two different genuine real positions. At eight products one
  may use history 35.
* $Y$ has the prescribed block and one may specify its six
  additional entries at $12,8,4,2,1,0$ arbitrarily.
* For the actual monic octic $S$ used in the last product of C,
  $$
      N=Z^2/S+O(X^4),\qquad
      Y=(Z^3/S)^{1/2}+O(X^{17})
       =(ZN)^{1/2}+O(X^{17}).                                     \tag{1}
  $$
  In particular this interpolation concerns the leading term
  and all drops through 26. A different eight-product
  ending gives even $N=[Z^2/S]_+$ with the same prefix.
* Fix any sufficiently negative real $d$, the coefficient on
  $X^2$ of the quartic $L$ in the fourth product. There are at
  least **four** choices with this $d$ and distinct third
  spaces. They depend analytically on the block locally.

There is additional freedom at row 17. Fix the entire prescribed
block through 18. Given any sufficiently distant positive or
negative value $a$ for $Y_{17}$, one can meet it exactly, now
allowing $d$ to vary. There are two choices for which, writing
$B=[X^{17}]\,(ZN)^{1/2}$, the ratios respectively satisfy
$$
                      7/4<B/a<2,\qquad
                   1/1500<B/a<1/1000 .                             \tag{2}
$$
Thus the two **geometric** values lie on opposite sides of the
same actual value. The theorem asserts no connected family between
the two solutions.

The lower coefficients of $Y$ still uncontrolled in the main
assertion are $17,16,15,14,13,11,10,9,7,6,5,3$.
The lower and upper targets $Z,N$ are *outputs*, not independent
inputs. We do not obtain the typical costs from this theorem.
[The fixed-prefix calculation](GEOMETRIC-44.md) explains why
the choice of the common products must be made with care.

## 1. An ordinary real coefficient map

For this section $d=-1$. Use 47 entries $z_0,\ldots,z_{46}$ and
let $[i]_D$ mean the linear combination on list $D$ starting with
$z_i$. Set
$$
\begin{aligned}
 L&=X^4-X^2+z_0 X,\\
 H&=X^8+[1]_{(X^6,X^5,X^4,X^3,X^2,X)},\qquad T=HL,\\
 D&=(T,H,X^4,X^2,X,1),\quad
 D^+=(T,H,X^4,X^2,X),\quad E^+=(H,X^4,X^2,X),\\
 A_i&=(T+[i]_{E^+})^2-[i+4]_{E^+}^2\qquad(i=7,26),\qquad A=A_7,\\
 S&=H+[15]_{(X^4,X^2,X,1)},\quad
 Z=(A+[19]_{D^+}) S+[24]_{(T,H)},\\
 \lambda&=2(z_{26}-z_7),\qquad J=A_{26}-A+\lambda[41]_D,\\
 G&=J/\lambda,\qquad
             Y=(A+z_{34}G+[35]_D)G .
\end{aligned}                                                       \tag{3}
$$
These are actual products. As in [CUBIC-LINE](CUBIC-LINE.md)
one obtains $X^2,X^4,H,T$ in four, and each $A_i$ is a single
product of two real sums and differences. In particular $J$
has degree 20 when $\lambda\ne0$. The sixth product for $Z$
and seventh for $Y$ are displayed in (3). The last six old
readouts of $Y$ have been omitted. They control exactly the
extra entries in the theorem by descending triangular substitution,
without affecting (1).

Here is a direct real program for $N$. Write $C=A+[19]_{D^+}$,
$Q=[24]_{(T,H)}$, $W=[Q/S]_+$ and $R=Q-SW$.
Then $W\in\langle1,X,X^2,X^4\rangle$ and $\deg R\le6$
by $T=HL,\ S-H\in\langle1,X,X^2,X^4\rangle$.
Compute two products
$$
                      (C+W)(C-W\pm 2Q) .
$$
Their average times $S$ plus half their difference gives
$$
         N=(C+W)(S(C-W)+2Q)=Z^2/S-R^2/S .                          \tag{4}
$$
The difference has degree 36 since $z_{24}\ne0$, so this is
history 35. The error has order at most four. Alternatively
the last expression factored in (4) takes two more products
after the common five. Adjoin $X^3$ using one remaining product,
and the entire polynomial part of $R^2/S$ is a free readout.
This proves the exact alternative.

## 2. The square system

Let $Y_*$ be the prescribed monic centered input, with coefficients
below 18 set to zero. Use the 25 coefficients at drops $2,\ldots,26$
of
$$
       ((A+[35]_D)\lambda+z_{34}J)J-\lambda^2Y_*                 \tag{5}
$$
from degree 44. Append the 22 coefficients at the same drops
except $2,3,5$ of
$$
                          Z^3-SY_*^2                              \tag{6}
$$
from degree 96. The omitted entries necessarily vanish once
(5) is matched. To see this take the three additive logarithmic
drops of [the common prefix](CUBIC-INVARIANTS.md).
The identities on the entire chart are
$$
 [Z]=3[H]+2[L],\qquad [Y]=4[H]+3[L],\qquad [S]=[H].
$$
Consequently $3[Z]=[S]+2[Y]$. At drop five the ordinary entry
is recovered by adding the product of the second and third
drops. The leading and next entries already agree. It follows
that the 47 equations give precisely the stated block of $Y$
and the middle relation of (1), since the sum of the two
monic roots has order 44. Equation (4) gives the other comparison.

## 3. A uniform verified neighborhood

[The original coefficient test](geometric_joint.py) uses
python-flint with 360-bit real balls and assertions enabled.
For each of the two decimal starting vectors it performs five
midpoint Newton steps at $Y_*=X^{44}$ to get a dyadic center.
The seed is not taken as an exact solution. To differentiate with
respect to coordinate $i$, replace it by $z_i+X^{128}$.
All ordinary degrees are at most 96, so the coefficient block
with offset 128 is the exact column of the derivative, with no
carry between orders.

Let $\Phi$ be (5),(6) in the specified rows, $z_*$ one such
center, $B$ the inverse derivative there and $\rho=2^{-120}$.
The test on the entire closed maximum-norm box of radius $\rho$
gives
$$
 \|B\|_\infty<2^{28},\qquad
 \|B\Phi(z_*)\|_\infty<\rho/8,\qquad
             \sup\|I-BD\Phi\|_\infty<1/8 .
$$
All matrix norms are maximum absolute row sums. On both boxes
all parameters have magnitude below two, $0<|\lambda|<1$,
and $z_{24}\ne0$. The following strict bounds are also checked
on the boxes. At the monomial the columns $a,B'$ are the actual
and geometric seventeenth entries. To compute them use row 17
of (5) divided by $\lambda^2$ and row 69 of (6) divided by two
at the solution, respectively.

| Branch | $H_5$ | $\lambda$ | $a$ approximately | $B'$ approximately | Certified $B'/a$ |
| --- | --- | --- | ---: | ---: | --- |
| 1 | $<-1/10$ | negative | $-0.00247449$ | $-0.00446730$ | $(7/4,2)$ |
| 2 | $(-1/10,0)$ | positive | $-0.000003478$ | $-0.00000000294$ | $(1/1500,1/1000)$ |

For completeness there is no need to estimate the analytic
neighborhood numerically. Put $\eta=2^{-180}$ and let the 25
variable coefficients of $Y_*$ have absolute values at most
$\eta$. In the coefficient sum norm the change in $Y_*^2$
is below $51\eta$. The sum norm of $S$ is at most 21, and the
sum over all ten coefficient directions affecting $S$ is ten.
The change in (5) is multiplied by $\lambda^2$ whose derivative
has sum norm at most eight. Thus the change in $\Phi$ and that
in its derivative both have maximum row norm below $2^{11}\eta$.
After preconditioning this contributes less than $\rho/8$ in
each bound. The map $z\mapsto z-B\Phi(z)$ is a contraction of
the closed box into itself. This proves an actual real solution
on each branch throughout this neighborhood. Nonsingularity
and the implicit function theorem give analytic dependence.
The strict row-17 inequalities at the monomial persist in a
possibly smaller neighborhood by continuity.

## 4. Returning to an arbitrary high block

For a nonzero signed scale $s$ normalize the given target to
$s^{-44}Y_*(sX)$. For every sufficiently large $|s|$ this puts
all 25 entries inside §3. Undo the normalization by sending
each monic degree-$j$ polynomial $P$ to $s^jP(X/s)$.
All real product and space identities are preserved and
$d=-s^2$. The two choices of sign and the two branch boxes
give four distinct values of the octic entry $H_5$, hence four
different third spaces. The entries at 5 and 6 in a monic
octic are unchanged by older readouts. The argument is uniform
on compact families of prescribed blocks.

The actual seventeenth entry on each rescaled solution is
$s^{27}$ times an analytic function of $1/s$ with a nonzero
negative value at zero. It covers each sufficiently distant
tail with nonzero derivative, by taking either sign of $s$.
The geometric entry has the same rescaling, so the strict
ratios give (2). This step uses continuity only on the two
separate tails.

The [independent nine-equation check](MONOMIAL-9.md) uses
binomial series, triangular fifth-input recovery and a linear
six-row solve at the first center. It independently verifies
a nearby monomial solution and the sign of the first unforced
entry. The original 47-variable proof above suffices by itself.
[Replay of both proofs and the fixed-prefix arithmetic](geometric-joint-replay.txt).
All interval statements concern classical existence and regularity,
without an end-to-end Lean claim.
