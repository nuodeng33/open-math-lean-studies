# One monomial limit for a family of regular six-product sections

Use the degree-32 B chart with product degrees
$2,4,8,12,20,32$ and the raw weight convention of
[CONTINUOUS-SELECTION](CONTINUOUS-SELECTION.md).
Put $E=\langle1,X,X^2,X^4\rangle$,
$\mathcal L=X^{32}+E$, and work with centered monic outputs.
Let $\pi_E$ retain the four ordinary coefficients in $E$.

Consider the family of all $Y$ satisfying (1) of
[the pure-center test](PURE-RADIUS-32.md) at some centered
monic quartic $Q$ with $\rho(Q)>0$. Include $\mathcal L$ itself.
There is a single choice of raw six-product weights $\Theta(Y)$
on this family with the following properties.

* It is piecewise real analytic off $\mathcal L$, using finitely
  many regular local B sections in normalized coordinates.
* At each $Y_*=X^{32}+e_*$ in $\mathcal L$, it satisfies
  $$
           \|\Theta(Y)-\Theta(Y_*)\|_\infty
                     \le C\|Y-Y_*\|_\infty^{1/2}
                \qquad (\|Y-Y_*\|_\infty\le1).                    \tag{1}
  $$
  The constant is independent of $e_*$. The estimate compares $Y$ in the indicated restricted family with a
  fixed $Y_*$ in $\mathcal L$. Points $Y_*$ themselves use the
  monomial circuit with a variable linear readout. Two nearby points
  outside $\mathcal L$ can lie in different pieces with a jump in
  weights.
* Each positive weighted ray uses a fixed normalized choice.
  Its weights are polynomial functions of the positive dilation
  parameter and extend to that parameter equal to zero.

This is compatible with the
[absence of any continuous section on a full neighborhood](LOW-SELECTION-67.md).
In particular the selected domains are restricted. The result
also applies to any smaller positive constant in the pure-center
test.

## 1. One choice rule using just the output

For $Y\notin\mathcal L$ in the indicated family put
$$
  M=\max\{|Y_{30}|^{1/2},|Y_{29}|^{1/3},|Y_{28}|^{1/4}\},\qquad
  \widehat Y(X)=M^{-32}(Y-\pi_EY)(MX).
$$
The normalized outputs form a compact set of regular B targets.
Indeed we may first take $\rho(Q)=1$ by positive dilation, without
changing $\widehat Y$. The shape set is compact, and after removing
the four readouts all perturbations in the weighted test form
a fixed closed box. For such $Q=X^4+aX^2+bX+c$ the top three
coefficients of $Q^8$ are $8a,8b,8c+28a^2$ at degrees $30,29,28$.
If either $|a|$ or $|b|$ is at least $1/8$, one of the first
two magnitudes is at least one. Otherwise $|c|=1$ and the third
magnitude exceeds seven. Thus $M$ stays away from zero after
this first normalization. This proves compactness, and the
second normalization preserves the regular B family.

At each normalized target a local real analytic section follows
by inversion in the chart. Normalize the factors of each product
to be monic, adjusting all subsequent weights and the readout.
Leading coefficients are nonzero, so this preserves real analytic
dependence on a smaller neighborhood. The first two products can
be taken exactly $X^2,X^4$. In particular there is no
degree-one correction in the second gate's quadratic factors.
This follows from the explicit physical construction, which
forms these two powers before the quartic basis is used.

Choose finitely many open balls covering the compact normalized
set, each with closure in a section neighborhood. The associated
weights on these balls have a common finite bound. Use the first
ball containing $\widehat Y$. This needs no choice of a quartic
representing $Y$. The rule extends to all $Y$ with $M>0$ whose
normalized output belongs to this union. Separating the cases
of the maximum, the signs and the first matching ball gives the
finite piecewise analytic rule.

## 2. Convergence of the actual raw weights

The degrees of the ordered factors can be taken as
$$
           (1,1),\ (2,2),\ (4,4),\ (8,4),\ (12,8),\ (20,12).
$$
For the monic normalized program let $Z_i$ be its raw products of
degrees $D_i$. To restore $Y-\pi_EY$, form
$M^{D_i}Z_i(X/M)$ at gate $i$. In a factor of degree $d$, the
coefficient on an earlier register of degree $l$ is multiplied
by $M^{d-l}$, with $l=0,1$ for $1,X$. This follows by substitution
in the actual gate equations. The readout obeys the same rule
with $d=32$. Each factor has a unique highest-degree register
with coefficient one. Apart from the two fixed initial products,
the degree gaps to all lower registers are at least two.
The scaled readout adds $\pi_EY$ directly using $1,X,X^2,X^4$.

Consequently every such choice approaches the same program:
form the monomial sequence
$X^2,X^4,X^8,X^{12},X^{20},X^{32}$ using the listed ordered
degrees, and add $\pi_EY$. Use precisely this program on
$\mathcal L$. For $M\le1$ the distance in weights to that
program is $O(M^2)$ uniformly over all normalized choices.
Writing $\delta=\|Y-Y_*\|_\infty\le1$, we have
$M\le\delta^{1/4}$ and
$\|\pi_EY-e_*\|_\infty\le\delta$. This proves (1).
The formula on positive weighted rays follows because
$Y(X)\mapsto t^{32}Y(X/t)$ multiplies $M$ by $t$ and leaves
$\widehat Y$ unchanged. Each exponent on the raw weights is
a nonnegative integer.

## 3. A corresponding estimate on the three-axis family

The same argument gives a bounded choice extending pointwise
to $\mathcal L$ on the ordinary three-axis cone from
[ORDINARY-356](ORDINARY-356.md). Here take
$$
      M=\max_{i=3,5,6}|Y_i|^{1/(32-i)}
$$
and use only targets with $M>0$ and
$|Y_j|\le\epsilon M^{32-j}$ for $7\le j\le30$.
For sufficiently small fixed $\epsilon>0$ the normalized set
is compact in the regular B image by the three-axis theorem.
The identical degree gaps give $O(M^2)$ in weights and hence
the exponent $2/29$ at every point of $\mathcal L$. For a
choice on the union of the two cones, prioritize the pure-center
cone. Both rules have the same monomial limit. No exponent
optimality is claimed.
