# O8 — convergent logits at a divergent activation scale

Use the original simultaneous iteration at positive diversity,
$L\ge4$, any fixed finite width $m$ and any fixed step
$\eta>0$. We use [the update notation](SECANT-EXPANSION.md),
now with $m$ rows, and write
\[
 Z_{ij}=[u_j\cdot x_i]_+,\quad P=\max_{i,j} Z_{ij},\quad
 A=\|a\|,\quad f=Za,\quad
 G(f)=\log2-\sum_i\omega_i\log(1+e^{-y_i f_i}).
\]
$Z$ is the matrix of training activations and $f$ the vector of
**unsigned** training logits, before multiplication by the labels.
The weights are positive. In particular $G$ is strictly concave
in $f$, with gradient $(y_i\beta_i)_i$ and readout gradient
$g=Z^\top\nabla G(f)$.

**Theorem 1.** Deterministically, if
\[
                   P\to\infty,\qquad PA\le C                   \tag{1}
\]
on a tail, then $f$ converges to a single vector in a finite
list depending only on the data and width. On windows of
length proportional to $P^2$ with sufficiently small constant
of proportionality, the hidden displacements are uniformly
$o(P)$. No upper bound on inactive preactivation depths,
mask changes or the fixed step is needed.

[The full rank estimate](FULL-RANK-PASSAGES.md) shows that
$Z/P$ must approach the rank-deficient matrices. At width two
[the moving direction argument](MOVING-READOUT-DIRECTION.md)
then makes (1) a Gaussian null event.

## 1. Fixed scale on a short window

Take any sequence of late starts $k$ and freeze $S=P_k$ for
one window. Since $|P_{n+1}-P_n|\le\eta B^2 A_n$, we have
$S/2\le P_n\le2S$ throughout a fixed positive time interval
$[0,\tau]$ in steps of size $\eta/S^2$, including one extra
step, for all large $S$. Indeed up to the first exit each
step costs at most $2\eta B^2 C/S$, so choose
$2\tau B^2(C+1)<1/4$. Set
\[
 b_n=S a_n,\quad X_n=Z_n/S,\quad
 w_{j,n}=(u_{j,n}-u_{j,k})/S .
\]
Here $\|b_n\|\le2C$. The linear interpolations of $w_j$ start
at zero and have uniformly bounded velocities
$b_{j,n}h_{j,n}$ with
$h_{j,n}=\sum_{u_{j,n}\cdot x_i>0}y_i\beta_{i,n}x_i$.
Pass to a subsequence with uniform limits $w_j(t)$ and
initial scaled preactivations tending to
$r_{ji}\in[-\infty,1]$. The step functions $X_n$ converge
uniformly to the Lipschitz matrix
\[
                 X_{ij}(t)=[r_{ji}+x_i\cdot w_j(t)]_+
\]
with zero entry for $r_{ji}=-\infty$. This formula does
not require bounded starting hidden vectors.

At every vertex
\[
      X_n^\top\nabla G(f_n)
          =g_n/S=(b_{n+1}-b_n)/(\eta S^2)=O(S^{-2}).
\]
For any sequence of vertex times tending to $t$, each
cluster point $b$ of the bounded readouts maximizes
$G(X(t)b)$ over all readouts, by concavity and stationarity.
All such maximizers give the same logit vector $F(t)$ by
strict concavity in logits. At every time there is at
least one maximizer of norm at most $2C$. Selecting these
along any sequence of times and taking cluster points
shows continuity of $F$. Hence $f_n$ converges to $F$
uniformly on the window, by the same subsequence argument.
In particular $\beta_{i,n}\to\beta_i(F)$ uniformly.

## 2. Loss on a limiting window

Take weak $L^2$ limits $\bar b_j$ of the readout step
functions and also weak limits of their products with
each activity bit. Uniform convergence of $X_n,f_n$ gives
$X\bar b=F$ almost everywhere. Write $I_j(t)$ for the
strictly positive limiting preactivations and $T_j(t)$ for
the finite zero ones. On strict regions the activity bits
agree locally for all sufficiently large indices. Passing
to the limit in the hidden velocities gives almost everywhere
\[
 \dot w_j=\bar b_j\sum_{i\in I_j} y_i\beta_i(F)x_i + e_j,
                 \qquad e_j\in\operatorname{span}\{x_i:i\in T_j\}.
                                                               \tag{2}
\]
A scalar Lipschitz function has derivative zero almost
everywhere on any one level set. Applied to the finitely
many evaluations this gives $\dot w_j\perp e_j$ and
$\dot X_{ij}=\mathbf1_{i\in I_j}x_i\cdot\dot w_j$ a.e.
In particular the tie contribution need not be identified.

The value $V(t)=G(F(t))$ is Lipschitz. It is the maximum
over the same compact ball of readouts at every time,
of functions uniformly Lipschitz in time. At a point of
differentiability of $V$ and $X$ where $X\bar b=F$, freeze
$b=\bar b(t)$. The difference $V(s)-G(X(s)b)$ has a
minimum of zero at $s=t$, so its derivative vanishes.
Together with (2) this yields
\[
            V'(t)=\nabla G(F(t))\cdot\dot X(t)\bar b(t)
                          =\sum_j\|\dot w_j(t)\|^2 .          \tag{3}
\]
Thus every limiting window has nondecreasing improvement.
This statement is about the rescaled limit. The original
iteration need not have monotone loss.

## 3. The finite list and convergence

If $V$ is constant on a window, (3) makes all $w_j$ constant,
so $X$ and $F$ are constant too. Pick any time where the
identities above hold. Put
\[
 H_j=\{(\mathbf1_{i\in I_j}x_i\cdot d)_i:
                     d\in\mathbb R^3,\ x_i\cdot d=0\ (i\in T_j)\}.
\]
The $j$-th column of $X$ belongs to $H_j$. Indeed the
finite initial evaluations $(r_{ji})_{i:r_{ji}>-\infty}$
belong to the image of the corresponding linear evaluation
map since that image is closed. Add $w_j$ to a realizing
vector. The dropped inputs are zeroed by the indicator.
Equation (2) now shows that $\nabla G(F)$ annihilates
$H_j$ whenever $\bar b_j\ne0$. Since $F=X\bar b$, it
maximizes $G$ on the sum of those $H_j$. There are finitely
many choices of the sets and the contributing rows. Keep
the unique maximizer on each resulting subspace where it
exists, including zero for the empty sum. This is the
claimed finite list.

The actual logit increments tend to zero by §1, since
any putative exceptional subsequence could start windows
and the first two vertices tend to the same limit. Suppose
the bounded $G(f_k)$ has different lower and upper limits.
Choose a level strictly between them outside the finite
list of stationary values, and a second level strictly
between the lower limit and this level. Consider repeated
downcrossings, starting at the last vertex at or above
the first level before reaching the second. The starting
values tend to the first level. On a subsequential limiting
window the lower level cannot be reached, even at times
tending to zero, by uniform convergence and (3). Thus all
subsequent vertices of that window are below the first
level. Its limiting value is constant, contradicting the
choice of level. This proves convergence of the values.

Every limiting window is therefore stationary, and every
cluster logit lies on the finite list. A bounded sequence
with vanishing jumps and only finitely many cluster points
converges, by taking disjoint neighborhoods. Finally the
uniform limit of every rescaled hidden displacement curve
is zero by (3) and its initial value. This proves the
uniform displacement assertion.
