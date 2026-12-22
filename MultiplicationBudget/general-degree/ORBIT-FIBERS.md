# Whole comparison fibers by translating a single input

Take any pair $(r,n)$ among $(32,44),(44,56),(32,56)$
and **any** monic real $D$ of degree $k=n-r$. Neither the divisor
nor the source needs a genericity condition. Write $K_j$ for
the full same-degree closure at degree $j$ with its indicated
budget, and $H_j$ for its open complement in that degree.
Here the subscripts are **degrees**, unlike the budget indices
in [TYPICAL-COST](TYPICAL-COST.md).
Let $\pi_D$ denote ordinary polynomial quotient.

**Theorem.** There are two independent conclusions.

* For every real polynomial $P$ of degree $r$ there is a real
  $t$ such that
  $$
                D(X)P(X+t)+R\in K_n
                       \qquad\text{for every } R\in\Pi_{n-4}.        \tag{1}
  $$
  This includes every ordinary division remainder at once.
* For every real polynomial $Y$ of degree $n$ there is a real
  $u$ such that
  $$
               \pi_D(Y(X+u))+S\in K_r
                       \qquad\text{for every } S\in\Pi_{r-4}.        \tag{2}
  $$
  Equivalently the addition can be made before division,
  allowing all entries through $n-4$ to vary there.

In both cases we land in the closure of the regular real image
of the specific history in [THIRD-DROP](THIRD-DROP.md),
and at 32 in the closure of the intersection of all three
regular real images. In particular every connected component of
any open gap admits such a representative without changing the
source cost even at exceptional points. We do not require the
receiving program to contain the source, the divisor or an
inverse of the source.

The input changes are translations only. In either statement
one can additionally prescribe any nonzero dilation before
applying the theorem. If preserving the connected component
of the original target, use positive dilation. At most three
translation candidates are required in each step.

## 1. A signed-degree identity

For a monic $W$ of degree $j$ write $b(W)=W_{j-1}/j$.
Denote the coefficients at drops two and three after replacing
$X$ by $X-b(W)$ by $\alpha(W),\beta(W)$. Write $\gamma(W)$
for the coefficient at drop five there. The definitions extend
by monic normalization to either leading sign.

It is convenient to allow a signed degree $l$ for the second
factor. Use the formal Laurent series at infinity of two monic
factors with signed degrees $m,l$, total $N=m+l>0$. The first
degree is positive. The second factor will be $D$ or $1/D$.
The latter has degree $-k$, has the same $b$ as $D$, and its
$\alpha,\beta$ are the negatives of those of $D$. In a common
coordinate, let $w$ be the difference of the two centers $b_1-b_2$.
Then the third centered coefficient of their product is
$$
         B(w)=\beta_1+\beta_2+
          \frac{2(m\alpha_2-l\alpha_1)}{N}w+
                     \frac{ml(l-m)}{3N^2}w^3 .                     \tag{3}
$$
Indeed after centering the product, the two residual shifts
are $lw/N,-mw/N$. For a centered Laurent series with leading
power $m$, the third coefficient of the formal logarithm of
its translated series divided by $X^m$ is
$\beta_1-2\alpha_1 s+ms^3/3$ at shift $s$, by expanding the
three terms. Add the logarithms. Because the first combined
drop is zero, the third logarithmic coefficient is exactly
the ordinary one. Taking a polynomial quotient preserves all
of the required high entries.

Apply (3) to $(m,l)=(r,k)$ for (1) and to $(n,-k)$ for (2).
In each case $ml(l-m)\ne0$ and varying the translation of
the first input varies $w$ through the whole real line.
A nonconstant real cubic has a real zero. This choice makes
the receiving third drop zero independently of **all** the
changes allowed in (1) or (2). Apply THIRD-DROP. The path
of translations and its inverse are free changes on real
programs at fixed exact degree, and hence preserve all costs
and gap components along the path. This proves the theorem.

## 2. Regular programs in a neighborhood

For a fixed divisor and general source **every** root of
(3) is simple and has nonzero receiving fifth coefficient
before the optional changes. Indeed $\beta_1$ occurs with
coefficient one in (3). After fixing the preceding three rows
and the next row of the first factor, its row at drop five
occurs independently with coefficient one in the fifth drop
of the centered result. This holds also on division by the
fixed divisor. A finite list of forbidden values can be avoided
simultaneously. Equivalently use the discriminant of (3) and
its resultant with the fifth-drop polynomial.

It follows that for a general source at any real root,
all additions through $N-6$ give **interior** of the corresponding
closure. They leave the two designated coefficients unchanged.
On either side at all sufficiently close translations and for
all additions in any prescribed compact part of $\Pi_{N-6}$
there are regular exact programs. Use the explicit inequality
of THIRD-DROP with the fifth drop bounded away from zero.
The real crossing is simple, so the interval can be chosen
on both sides. This also works with arbitrary changes of the
four free entries in the receiving centered coordinates.

The compact bound may grow with the reciprocal third drop.
For example take the usual remainder space $\Pi_{k-1}$
in (1) and keep the fixed source near the chosen simple crossing.
There is a $c>0$ such that all remainders satisfying
$$
                 \|R\|\le c|\beta|^{-(r-4)/2}                     \tag{4}
$$
are allowed for sufficiently small nonzero receiving $\beta$.
For this stronger assertion use (3) in THIRD-DROP directly,
without first bounding the common weighted norm. In its notation
$s^2=\beta/(a\gamma)$ and $t=s^5\gamma$. Centering has bounded
operator norm on the remainder space in this neighborhood.
An odd row $i\le k-1$ changes the normalized target by at most
a constant times $s^{n-i-5}\|R\|$, with exponent at least $r-4$.
Even rows have exponent at least $r+2$. The fixed unperturbed
terms tend to the required angular center. Decrease $c$ to stay
in the strict contraction box. This proves (4) even for
unbounded families of remainders. It is a guaranteed range,
not a necessary size restriction for arbitrary programs.

## 3. Both steps of the three-budget chain

Take arbitrary monic $D_1,D_2$ of degree twelve, equal if desired.
From **any** degree-32 source $P$ there are $t,u$ with
$$
 \begin{aligned}
    Y&=D_1P(X+t)+R_1\in K_{44},\\
    Z&=D_2Y(X+u)+R_2\in K_{56}
 \end{aligned}                                                     \tag{5}
$$
for **all** $R_1\in\Pi_{40}, R_2\in\Pi_{52}$.
Choose the translations successively by (1). The second one
uses only the leading four coefficients of $Y$, which are
independent of $R_1$. Translating differences through degree 40
does not increase their degree. The same argument works downward
from any degree-56 source with successive divisions by $D_2,D_1$
and **all** changes through degree 40 after the first quotient
and through 28 after the second. From a 44 source one can use
(1) and (2) independently. For ordinary remainders and with
no intermediate translation a direct $32\to56$ application
uses $D=D_1D_2$. It does not require simultaneous success
of the middle target.

This extends the translating versions of
[the earlier divisor theorem](UNIVERSAL-DIVISOR.md) to every
divisor and larger spaces of corrections. Its version with
no intermediate translation and simultaneous middle success
has different requirements.

[Separation of third spaces](ODD-PREFIX-SEPARATION.md) shows that
the selected upper programs near the crossing need not reflect any
lower inverse even with independent affine input changes.

## 4. Exact scope for gap propagation

For example if $H_r$ is nonempty then in **each** of its
components there is a $P'$ such that no choice of remainder
at all in $D P'+\Pi_{k-1}$ puts the output in $H_n$.
Likewise in each possible upper component a translated source
has quotient in $K_r$, even with arbitrary lower corrections
through $r-4$. These exclusion statements hold even for
$D=X^{12}$ in both adjacent comparisons. They cover the union
of the other budget's histories, not just a failed shared
prefix. On general choices the stronger regular statements
apply in intervals in the very same gap component, with the
given compact or growing bounds.

Thus a pointwise transfer required on *every representative*
of a missing component would itself exclude the source gap.
An implication merely asserting **existence** of some gap at
the other degree has different quantifiers. None of (1)–(5)
proves or disproves any such implication.
