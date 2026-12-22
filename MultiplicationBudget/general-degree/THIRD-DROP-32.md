# The third descending coefficient at degree 32 in all three histories

This is the sharper six-product constant for the [common three-budget theorem](THIRD-DROP.md).

Use the 27 original active coordinates of
[J14 §2](../degree32/function-field-abc/J14/README.md) for A and
[J15 §2](../degree32/function-field-abc/J15/README.md) for B and C.
In each case the four readouts in $E=\langle1,X,X^2,X^4\rangle$
are free. Use centered monic data, and put
$$
 I=\{3,5,6,\ldots,30\},\quad w_j=32-j,\quad
 R=\max_{j\in I}|Y_j|^{1/w_j},\qquad
 \beta=Y_{29},\quad \gamma=Y_{27},\quad \eta=2^{-43}.
$$

**Theorem.** The following condition gives regular real programs
in **each** of A, B, C at the very same target:
$$
                     0<|\beta|R^7\le\eta\gamma^2 .                 \tag{1}
$$
Every target with $\beta=0$ belongs to the closure of the intersection
of the three regular real images. Wherever $\beta=0$ and $\gamma\ne0$,
it is an interior point of this closure in the entire coefficient
slice. The closure of any gap for one of these histories, or for
the full budget, must satisfy
$$
                        \gamma^2\le 2^{43}|\beta|R^7 .
$$
These conclusions also allow arbitrary input translations and nonzero
output scalings, applying the test after returning to centered monic
coordinates. They do not settle density away from this region.

## 1. Parity and the square test

Write $F$ for any of the three maps to $I$. In zero-based order
the weights of its inputs are as follows. A weight is the drop
from the monic degree of the corresponding expression.

| chart | weights |
| --- | --- |
| A | 2,3,5,2,3,6,7,9,2,3,4,4,8,10,11,12,13,14,15,16,4,8,12,14,15,20,24 |
| B | 2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11,12,16,18,19,20,24 |
| C | 2,3,4,5,6,7,8,2,3,4,6,7,8,9,10,11,12,4,8,10,11,16,20,22,23,24,20 |

Each $F_j$ has weight $w_j$. Multiply the odd-weight inputs by $t$
and call the resulting vector $z(t)$. The polynomials
$F_j(z(t))$ are even or odd in $t$ according to the parity of $j$.
Their degrees in $t$ are at most four. In A the degree-16 mean
has degree at most two in $t$, the difference at most one.
In B and C the octic, twelve and both operand corrections have
degree at most one in $t$.

For $\tau=t^2$ denote by $G_\tau(z)$ the even output rows together
with the odd output rows divided by $t$. This extends polynomially
to all signed $\tau$. Write $e_j$ for the coordinate vector in
the active target.

**Verified input.** In each chart there is a real $a$, $1<|a|<10$,
such that $G_0(z)=e_{27}+a e_{29}$ at a regular point. In addition,
the following entire box has regular real inverses:
$$
   |\tau|\le\eta,\qquad
        \|G_\tau(z)-(e_{27}+a e_{29})\|_\infty\le\eta.             \tag{2}
$$
Here the meaning is that every target in the displayed ball for
every indicated $\tau$ has some such inverse. The guard values at
the *unscaled* inverse $z$ are bounded away from zero.

One certificate for $a$ covers $-a$ as well. Change every input
of weight $w$ by sign $(-1)^{w/2}$ for even $w$, and by sign
$(-1)^{(w-5)/2}$ for odd $w$. Denote this map by $S$, using the
same rule on the target. A monomial contributing to row $j$ and
having $k$ odd inputs counted with multiplicity acquires sign
$(-1)^{(w_j-5k)/2}$. Hence
$$
                    G_\tau(Sz)=S G_{-\tau}(z).
$$
The target signs preserve row 27 and reverse row 29. Both
Jacobians are related by invertible signed coordinate changes.

In the notation of J14 and J15 the guards used are $B,q,h_p$
and for A also $b,h_L$, where
$$
 h(k,l)=\chi-A l-B k+2kl,\qquad
 h_p=h(d-A,f-B),\qquad h_L=h(a_{\rm A},b).
$$
Here $a_{\rm A}$ is the coefficient of $X^2$ in A's extra quartic.
The guards are weighted homogeneous and are either even-input
coordinates or linear in the odd inputs. Their nonvanishing
persists under $S$ and under the substitution $z\mapsto z(t)$
for $t\ne0$. The real readback of the six products therefore
applies whenever $t\ne0$. No assertion about readback at $t=0$
is required.

## 2. Scale choice

By dilation take $R=1$. Then $0<|\beta|\le\eta\gamma^2$ and all
active entries have absolute value at most one.
In each chart choose the sign of $a$ so that
$$
       \lambda^2=a\gamma/\beta>0,\qquad
                 t=\gamma/\lambda^5 .
$$
Thus $\lambda^{-2}\le\eta|\gamma|$, and $0<t^2\le\eta$.
For the polynomial $\lambda^{-32}Y(\lambda X)$ divide its odd
active entries by $t$ and keep the even entries. The entries at
27 and 29 are exactly $1,a$. All even active entries have absolute
value at most $\lambda^{-2}\le\eta$. For odd $j<27$ the bound is
$$
                 |Y_j/\gamma|\,\lambda^{j-27}
                         \le \lambda^{-2}/|\gamma|\le\eta .
$$
This proves (1) by (2), since division of odd rows and scaling of
odd inputs are invertible at $t\ne0$. Undo both dilations and
restore the four readouts. The argument also proves regularity
in all 31 centered monic coordinates by triangularity.

At $\beta=0$, $\gamma\ne0$ condition (1) holds on a punctured
neighborhood obtained by removing only the hyperplane $\beta=0$.
Taking closures gives the ambient interior statement. At
$\beta=\gamma=0$ take limits of the preceding points. This also
proves the stated constraint on gap closures.

## 3. Arithmetic verification

Use [odd_six_arb.py](odd_six_arb.py), [odd-six-seeds.txt](odd-six-seeds.txt) and
[the replay](odd-six-replay.txt). The proposal in each chart has
the order of J14 or J15, in units of $10^{-16}$. The single
fixed coordinate in the next table replaces the equation for
output row 29, and is set equal to one. Values of $a$ are
rounded.

| chart | zero-based fixed input | $a$ |
| --- | --- | ---: |
| A | 23 ($n_2$) | −8.25935670464 |
| B | 19 ($u_2$) | 2.54601879113 |
| C | 19 ($u_2$) | 1.77651635089 |

For a row let $A_0,A_1,A_2$ denote its values before division at
$t=0,1,2$. As a polynomial in $\tau$ its normalized value is
$$
 \begin{cases}
 (8A_1-A_2+\tau(A_2-2A_1))/6,& j\ \text{odd},\\
 A_0+\tau(16A_1-A_2-15A_0+\tau(A_2-4A_1+3A_0))/12,
        & j\ \text{even}.
 \end{cases}
$$
For each input column first add $X^{40}$ to that coordinate and
take the block shifted by 40, using the same interpolation.
Each coefficient of a fixed perturbation order has ordinary
degree at most 32, so the shifted block is exactly the derivative.

Five midpoint Newton steps with the replacement row at $\tau=0$
give a center. With 224-bit real balls use a radius $2^{-85}$ in
maximum norm. For the derivative with the replacement and the
full derivative form the respective midpoint inverse matrices.
Both full-box preconditioned defects in induced maximum norm
are below $1/4$. The modified center residual after preconditioning
is below one fourth of the radius. Thus a zero exists, the
unmodified derivative is invertible there, and its actual row 29
defines the enclosed number $a$.

For the second test use the same center and the full inverse
preconditioner, now with radius $2^{-26}$. Include signed $\tau$
in $[-\eta,\eta]$, the entire enclosure of $a$, and arbitrary
row perturbations of radius $\eta$ for the center residual.
The same strict one-quarter tests hold. The guards have absolute
value above $1/20$ on the larger box. Contraction gives (2).
