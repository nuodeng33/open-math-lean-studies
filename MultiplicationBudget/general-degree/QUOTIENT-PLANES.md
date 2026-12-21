# Translation of an entire twelve-coordinate fiber from degree 32 to degree 44

Use the full real closures and open complements $H_m$ of
[TYPICAL-COST](TYPICAL-COST.md), allowing all histories and all
intermediate degrees. The [affine comparison](AFFINE-GAPS.md)
puts a lift in the regular interior for any **fixed** remainder,
uniformly over a compact set. Here we obtain a single quotient
for which **no remainder at all** can give an open gap at 44.
We specify how it can be chosen inside a hypothetical gap at 32.

## 1. Moving the center

Fix **any** monic real $D_0$ of degree 12, including $X^{12}$, and
write $\gamma=[X^{11}]D_0$. Let
$$
  P_a(X)=X^{32}+\sum_{i=5}^{30}p_i X^i+aX^4+B X^3+P_{\le2}(X),
  \qquad Q_{a,t,R}(X)=D_0(X)P_a(X+t)+R(X).
$$
With $\deg R\le11$ these are exactly the upper targets with ordinary
quotient $P_a(X+t)$. Write
$$
       t_0=\gamma/12,\quad c(t)=-(\gamma+32t)/44,\quad
       Y(X)=Q_{a,t,R}(X+c(t)).
$$
This $Y$ is monic and centered. Rows 17 through 42 are independent
of $a,B,P_{\le2},R$. At $t_0$ we have $t_0+c(t_0)=0$, and the map
$$
                (p_{30},\ldots,p_5)\longmapsto (Y_{42},\ldots,Y_{17})
$$
is affine triangular with unit diagonal by multiplication with
$D_0(X-t_0)$. For every fixed $D_0$, therefore, a general real
choice of just these 26 source coefficients gives the general
upper data and avoids the three projected lines at each limiting
mark in [LOG-PAIR-44 §§5–7](LOG-PAIR-44.md).

Use at least four distinct marked branches there, following them
real analytically for $t$ near $t_0$. Each imposes a plane equation
$\mathfrak l_j(Y)=0$ normalized with coefficient one at $Y_{15}$,
with no dependence on row 16 or any row below 15. Its pullback is
$$
              B+K_j(t)+s(t)a=0,\qquad
              s(t)=\frac7{11}(\gamma-12t).                        \tag{1}
$$
Indeed the coefficient of $a$ is
$[X^{15}]D_0(X+c)(X+c+t)^4=\gamma+16c+4t$, and $B$ contributes
exactly one. At $t_0$ the $K_j(t_0)$ are pairwise distinct for
general high data. Distinct normals separate the graphs at general
$(Y_{17},Y_{18})$. All exclusions use only the 26 specified
coefficients. More explicitly, after the exceptional conditions
on rows 19 and above, the mark incidence has finite fibers.
The excluded lines and pairwise equalities project into a
lower-dimensional semialgebraic set in the 26 coefficients.
The generality condition can include [PLANE-GAPS §2](PLANE-GAPS.md)
for the same source block.

## 2. A family of whole fibers with no upper gap

**Theorem.** For every such fixed $D_0$ and general $(p_i)_{i=5}^{30}$,
take **any** $B,P_{\le2}$. For every sufficiently large $|a|$, with
either sign, there are at least three distinct real translations
$t_j(a)$ tending to $t_0$ such that
$$
        Q_{a,t_j(a),R}\in\operatorname{int}\overline E_7
                               \qquad\text{for every } R\in\Pi_{11}. \tag{2}
$$
For general $B$ there are at least four. At a fixed such $a$ the
claim holds even for arbitrary additions of degree at most 14, and
also for an arbitrary multiple of $(X-c(t_j(a)))^{16}$ added to
the uncentered output. Those extra additions may change the quotient.

For each compact set of $R\in\Pi_{11}$, small changes of $t$ to
**either** side of $t_j(a)$ give genuine regular seven-product
programs simultaneously for every $R$ in that set. No common
thickness over all $R$ is asserted.

**Proof.** At most one numerator $B+K_j(t_0)$ is zero. For each
nonzero one solve $s(t)+(B+K_j(t))/a=0$ analytically in $1/a$
at zero. Since $s'(t_0)=-84/11$, the translations satisfy
$$
             t_j(a)=t_0+\frac{11}{84a}\big(B+K_j(t_0)\big)
                                 +O(a^{-2}).                       \tag{3}
$$
They are distinct. The projected-line exclusions persist locally
independently of $a,R$ by their dependence only on rows 17 and
above. Equation (1) and LOG-PAIR-44 now give (2) at **every**
point of the stated fiber, including the extra additions invisible
to the plane and its three guards. The derivative in $t$ of the
left side of (1) is nonzero at each solution for $|a|$ large.
Thus changing $t$ moves to either regular side for each fixed $R$.
Use a finite subcover on compact sets. $\square$

The theorem also has a fixed-translation form. For $t\ne t_0$
sufficiently close to $t_0$ the parallel lines given by (1) in the
$(a,B)$ plane each give (2) everywhere on the line. Their slopes
vary with $t$.

## 3. Consequence for the propagation problem

Suppose $H_6\ne\varnothing$. By openness and free normalization,
choose a point in it with general high coefficients as above.
Keep those coefficients and its cubic $B$ fixed. The
[line description](PLANE-GAPS.md) at 32 implies that the point's
horizontal line contains no horizontal attainable or limiting
line. There are only finitely many nonhorizontal lines in this
section of the full closure. Thus $P_a$ stays in $H_6$ for
**every** sufficiently large $|a|$. Input translation preserves the
full gap, so every $P_a(X+t_j(a))$ in (3) belongs to $H_6$
and has minimum cost exactly seven.

Consequently, for *each* prescribed degree-12 divisor, even the
pointwise rule
$$
  P\in H_6\ \Longrightarrow\
             \exists R\in\Pi_{11}\quad D_0P+R\in H_7               \tag{4}
$$
would force $H_6$ to be empty. Leading coefficients can be restored
by free nonzero scaling. At any such quotient no choice of $R$,
of any size, works. Even on a neighborhood of this quotient all
choices in any preassigned compact set of remainders fail, by (2)
and compactness. Thus a locally bounded rule on that neighborhood
cannot work even on a dense subset of it.

This is conditional on a lower gap. It gives no target proved to
be in $H_6$. Nor does it exclude a rule using only a specially
selected lower open subset or a variable divisor. The existence
implications between $H_6,H_7,H_8$ remain open. The entire argument
uses real programs or their actual same-degree limits, and the
exclusion in (2) does not require uniqueness of an inverse.
