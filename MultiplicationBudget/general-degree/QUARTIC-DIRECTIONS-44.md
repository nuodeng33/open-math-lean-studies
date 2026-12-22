# Seven products near eleventh powers of quartics

Let $Q$ be a real quartic of exact degree four. An affine input
change and scalar normalization reduce it to
$t=X^4+c_2 X^2+c_1 X+c_0$. Apply the corresponding normalization
to $Q^{11}+sD$, writing the result as $t^{11}+sD$ again. In the
unique expansion of $D\in\Pi_{44}$ over $1,X,X^2,X^3$ with
coefficients in $\mathbb R[t]$, let $D_i$ be the coefficient of
$X^3t^i$, $0\le i\le9$. Write
$$
        W=4\sum_{i=0}^9(D_i/D_9)t^i .
$$

**Theorem.** Suppose $D_9\ne0$ and either of the following holds.

* $W=4t^9+A t^8+B t^7$ with $(A,B)\ne(0,0)$.
* $W=4t^9+A t^i$ for some $0\le i\le8$ and $A\ne0$.

There is a neighborhood of $D$ in the full direction space and
$\eta>0$ such that for every $D'$ in that neighborhood and every
$0<|s|<\eta$, the target $Q^{11}+sD'$ has a regular seven-product
program. The other coefficients of $D$ are unrestricted.
The proof is in the exact-degree real model. It uses no other budget.

In particular the fraction covered by regular programs tends to one
in balls centered at $Q^{11}$ **inside each linear slice** obtained
by requiring $D_i=0$ for $0\le i\le6$, or by setting all but a
fixed pair $i,9$ of the ten entries to zero. Indeed the excluded
directions on the slice have measure zero, and the indicator of
coverage of a scaled unit ball tends almost everywhere to one
there. For the full space at an eleventh power use the independent
[cubic remainder test](QUARTIC-POWERS-67.md). That argument uses
$D_0\ne0$, whereas the present one can handle $D_0=0$.

The calculation uses nonzero intermediate terms in the first of
three layers, even though the first and second layers of the
limiting target are zero. [A reduction to two marked positions](QUARTIC-MARKS-44.md)
explains how these solutions were found.

## 1. The system and real recovery

First use the formal ring $\mathbb R[t,U]/(U^4)$ and the target
$$
                        t^{11}+U^3 W(t).
$$
Slot $4j+i$ is the coefficient of $t^j U^i$, $0\le i\le3$.
The free readout is $E=\langle1,U,U^2,t\rangle$.
Use eleven common coordinates $(k,h,j,n,i,v,g,\ell,a,r,s_0)$,
where $i,j$ in these formulas name coefficients. Set
$$
 \begin{aligned}
 H&=t^2+kUt+nU^2t+gU^3,\\
 T&=t^3+U(ht^2+jt)+U^2(it^2+vt)
           +U^3((g+nh+ki-2kn)t+\ell).
 \end{aligned}
$$
Each of two products uses fourteen coordinates
$(u,P,B,y,M_1,K_1,M_2,K_2,\phi_3,\phi_2,\phi_1,\phi_0,\phi_U,\phi_{U^2})$.
For a given block use
$$
 \begin{gathered}
 D_u=u^2-4P,\quad L=2T+uH+Bt+M_1U+M_2U^2,\quad
 N=H+yt+K_1 U+K_2 U^2,\\
 V_u=(L^2-D_uN^2)/4+\phi_3T+\phi_2H+
                       \phi_1t+\phi_0+\phi_U U+\phi_{U^2}U^2 .
 \end{gathered}                                                     \tag{1}
$$
Require $D_u>0$ and distinct positions $u_1,u_2$.
Take
$$
 \delta=u_1-u_2,\quad
 G=(V_{u_1}-V_{u_2})/\delta,\quad F=V_{u_1}-(a+u_1)G,\qquad
                      Y=FG+rT+s_0H \pmod E .                        \tag{2}
$$
The system matches the 39 slots from 3 to 42 except 4.
Slots 44 and 43 are automatically 1 and 0. The fourth-product
guard is
$$
                 b_*=g-n(h-k)-k(i-n)+2(h-k)(i-n).
$$

These same formulas work at $U=\epsilon X$ for any $\epsilon\ne0$,
using the actual multiplication table
$$
          U^4=\epsilon^4(t-c_0)-c_2\epsilon^2 U^2-c_1\epsilon^3 U .       \tag{3}
$$
Indeed the first two products give $X^2$ and $X^4$, hence $E$.
To obtain $H$ use the product
$(t+\alpha U+\beta U^2)(t+(k-\alpha)U+(n-\beta)U^2)$
with $\beta=(n-1)/2$ and $\alpha=g-k\beta$.
Its $U^3$ coefficient is $g$, and the remaining $U^4$ term
belongs to $E$. For $J=t+(h-k)U+(i-n)U^2$, the difference
$T-HJ$ is in the span of $E,H,tU,tU^2,U^3$ by (3).
The three columns $tJ,UJ,U^2J$ modulo $E,H$ have determinant
$-b_*$ in the last three coordinates. If $b_*\ne0$ the fourth
product of $H$ plus a suitable member of $E$ by $J$ recovers
$T$ up to an available readout. For each of the next two
products take $(L+\sqrt{D_u}N)(L-\sqrt{D_u}N)/4$.
The seventh product is $FG$.

Normalize the perturbed output by its leading coefficient and
translate the input to set slot 43 to zero. The first-order
corrections are multiples of $t^{11}$ and $t^{10}t'(X)$.
Neither affects the ten direction coefficients in the theorem.
Set $\epsilon^3=sD'_9/4$ using a real cube root.
The coefficients in the basis of (3) converge to those of
$t^{11}+U^3W$ as $s\to0,\ D'\to D$. In fact in the pure,
first and second layers the perturbations have orders
$O(|s|),O(|s|^{2/3}),O(|s|^{1/3})$ respectively.
The table converges to $U^4=0$, so a simple solution of
the 39 equations with strict guards persists by the implicit
function theorem. Reversing the free normalizations proves
the asserted full-space neighborhood property.

If every first-layer source coefficient were zero, the ten
first-layer output rows would depend to first order only on
nine columns. These are $k,h,j$ and the entries $M_1,K_1,\phi_U$
of each block. This would prevent rank 39.

## 2. Compact normalization of the certified directions

In the limit only, substitute $\lambda t,|\lambda|^{2/3}U$ into
the output and divide by $\lambda^{11}$ for real $\lambda\ne0$.
This divides the coefficient of $t^i$ in $W$ by $\lambda^{9-i}$.
The change preserves the real chart and regularity. For example
divide $H,T,V_u,G,F$ by $\lambda^2,\lambda^3,\lambda^6,\lambda^5,
\lambda^6$ respectively after substitution. Then $u$ changes
to $u/\lambda$, $P$ to $P/\lambda^2$ and $D_u$ to
$D_u/\lambda^2$. The fourth pivot is also multiplied by a nonzero
factor. All changes are invertible. The negative sign is used
in the limiting algebra before lifting.

For a single additional coefficient take
$|\lambda|=|A|^{1/(9-i)}$. Both signs of the normalized entry
are checked. For the first case of the theorem take
$|\lambda|=\max(|A|,\sqrt{|B|})$, choosing the sign so
$A/\lambda\ge0$. The three closed edges needed for the new pair are
$$
       (1,x),\ -1\le x\le1,\qquad
       (x,1),\ (x,-1),\ 0\le x\le1 .
$$
These are faces 0, 1 and 2 in that order.

## 3. Verification in the full equations

Run the following with python-flint and assertions enabled.

~~~sh
python -B quartic_axis44.py
python -B quartic_pair44.py
python -B quartic_marks44.py
~~~

The [physical tests](quartic_physical44.py) can be run with
`python -B quartic_physical44.py`.
See the [replay](quartic44-replay.txt). The first two scripts
use (1) and (2) directly. They clear the factor $\delta^2$ in
$Y$ **and the prescribed target**. Denote the resulting 39
residuals by $f$. Their derivative in the parameters is denoted
by $J$. At every root with nonzero $\delta$, the original
coefficient map has rank 39 if and only if $J$ is invertible.

For the [18 signed centers](quartic-axis44.json),
[the verifier](quartic_axis44.py) reads $i$, the sign and 39
integers in units of $10^{-14}$, in the coordinate order above.
At 180 bits take four Newton steps to propose a center $x_0$
and use $B_0=\operatorname{mid}(J(x_0)^{-1})$, $r_0=2^{-80}$.
Differentiation uses coefficients of a polynomial increment
on each axis. The script checks, on $X=x_0+[-r_0,r_0]^{39}$,
$$
 \|B_0 f(x_0)\|_\infty/r_0+
            \sup_{x\in X}\|I-B_0J(x)\|_\infty<1 .
$$
The actual upper bound is below $8\cdot10^{-18}$. This gives
an invertible derivative and a contraction into the box.
The two discriminants, $|\delta|$, $|b_*|$, and $|k|$
all exceed $0.06$ there.

For the [three closed edges](quartic-pair44.json) the records
contain face number, endpoints in units of $2^{-18}$ and
39 integers in the same units as before. The
[interval verifier](quartic_pair44.py) checks consecutive
endpoints. It uses 140-bit arithmetic, independently on each
closed interval. No matching of neighboring programs is required.

Map $[-1,1]$ to the prescribed interval with an affine parameter
$h_0$. Use the same four-step center and midpoint inverse at
the center of the interval. Build a degree-16 vector polynomial
$x(h_0)$ starting with that constant term. At order $j$ insert
the negative midpoint of $B_0[h_0^j]f(x(h_0),h_0)$ using only
the earlier terms. Evaluate the **full** residual and its
parameter Jacobian $J(h_0)$ there by polynomial arithmetic
and forward differentiation. Use a degree-six preconditioner
$$
 B_j=-\operatorname{mid}\left(\left(
            \sum_{i=1}^j B_{j-i}J_i\right)B_0\right),
                       \qquad 1\le j\le6 .
$$
For a polynomial matrix let $N$ be the sum of maximum row-sum
norms of its coefficients, and $R$ the maximum sum of absolute
coefficients in any residual coordinate. Put $r_0=2^{-39}$,
$M=N(B)$, $J_{<16}=\sum_{i<16}J_i h_0^i$.
On the tube $x(h_0)+[-r_0,r_0]^{39}$ bound the largest absolute
second derivative sum in any residual row by $C$. For this
calculation replace each source polynomial by its absolute
coefficient sum plus $r_0$ and a formal variable. Replace the
target polynomials by their absolute coefficient sums. In
the computation of $f$ replace subtraction by addition and
use absolute constant multipliers. Twice the coefficient of
the square of the formal variable bounds the required sum by
the product rule.

The checked bound is
$$
 N(I-BJ_{<16})+M N(J-J_{<16})+MC r_0+MR/r_0<1 .
$$
Thus for each fixed $h_0$ the map $x\mapsto x-B(h_0)f(x,h_0)$
contracts its closed box into itself, and $J$ is invertible on
that box. The guards and $k\ne0$ are checked on the entire tube.
The 26, 4 and 7 intervals on faces 0, 1 and 2 give bounds below
$0.052,0.0032,0.0034$, respectively.

These are classical proofs with interval checks. The third
script uses SymPy to check the algebra of the separate
[marked-position reduction](QUARTIC-MARKS-44.md). Neither
the reduction nor its genericity conditions are needed for
the interval proof.
