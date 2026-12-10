# Two low-rank single-frequency exact fits at width nine

For the [MAIS O6 model](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) at $p=5$ and $H=9$, there are single-frequency exact fits with all nine units active and Jacobian ranks $102$ and $101$. The rank-$102$ fit has the same norm as the canonical Fourier fit, and the rank-$101$ fit has smaller norm. Thus the rank lower bound stated as condition C2 in [MAIS issue #21](https://github.com/Math-for-AI-Safety/MAIS/issues/21), including the proposed weaker bound $103$, fails even inside the prescribed ball. The local learning coefficient at the rank-$102$ example is at least $51.5$. These examples disprove the rank condition at width nine. It leaves the stratum-wide learning-coefficient lower bound at this width open.

## Construction within the prescribed ball

Write $C_k(a)=\cos(2\pi ka/5)$ and $S_k(a)=\sin(2\pi ka/5)$. For $k=1,2$, the [A6 canonical Fourier fit](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex#L216-L253) uses cosine-channel pairs with hidden preactivations $(C_k(a)+C_k(b),S_k(a)-S_k(b))$. Their output columns both equal $C_k/5$. The sine-channel preactivations are
$$
\ell_1=S_k(a)+C_k(b),\qquad \ell_2=C_k(a)+S_k(b)
$$
with output column $S_k/5$ for each. In each orbit, replace this latter pair by
$$
\frac{\ell_1+\ell_2}{\sqrt2},\qquad
\frac{\ell_2-\ell_1}{\sqrt2}.
$$
The pair's sum of squares is preserved and its output columns remain unchanged. The same orthogonal rotation is applied to the pair of left lookup tables and the pair of right lookup tables, so their Euclidean norm is preserved. Leave the constant unit unchanged. All nine units stay active and retain the canonical single-frequency support. In particular the modified fit is strictly within $R_5=1+\|w^F\|$.

The literal single-frequency condition applies only to active units. An inactive unit either has $V_j=0$ or has identically zero preactivation. If $V_j=0$, its input tables may contain arbitrary frequencies and its output-column derivative is the preactivation squared. If the preactivation is identically zero, both parts of its derivative vanish. The counterexample has no such degeneracy.

## Exact rank verification

A nonzero per-unit rescaling of the two input lookup tables and inverse-square rescaling of the output column preserves the network and is an invertible linear map on parameters. Thus we may omit $1/\sqrt2$ in the rotated lookup tables and divide their output columns by two for the calculation. Rank and local learning coefficient are invariant under this change of coordinates.

Use Fourier coordinates in each of the three group indices. With basis $e_j(a)=\exp(2\pi ija/5)$, multiplication is convolution modulo five. In these coordinates every parameter and Jacobian entry of the rescaled fit is in $\mathbb Q(i)$, since the cosine and sine may be written as $(e_k+e_{-k})/2$ and $(e_k-e_{-k})/(2i)$. The three invertible Fourier transforms on the real model's complexification preserve Jacobian rank.

The [exact checker](verify_single_frequency_rank_counterexample.py) first verifies every target coefficient. It then builds the $125\times135$ matrix with columns obtained by expanding
$$
df=\sum_j\dot V_j\ell_j^2+2V_j\ell_j(\dot u'_j+\dot u''_j).
$$
It computes the exact rank over $\mathbb Q(i)$ for the unrotated fit and for the three nonempty choices of rotated orbits.

| Rotated orbits | Exact rank |
| --- | ---: |
| None | 105 |
| $1$ only | 104 |
| $2$ only | 103 |
| $1$ and $2$ | 102 |

## An exact fit of rank 101

Use two real unit coefficient vectors in each orbit:
$$
k=1:\quad(1,0),\ (2,1)/\sqrt5;\qquad
k=2:\quad(-1,2)/\sqrt5,\ (2,-1)/\sqrt5.
$$
For a vector $(x,y)$, write $P=xC_k+yS_k$ and $P^\perp=-yC_k+xS_k$. Its two preactivations are $P(a)+P(b)$ and $P^\perp(a)-P^\perp(b)$, with a common output vector $V$. The sum of the two squares is
$$
2+2\bigl((x^2-y^2)C_k(a+b)+2xy S_k(a+b)\bigr).
$$
The two doubled vectors $(x^2-y^2,2xy)$ in each orbit are linearly independent. Take the two output columns from the rows of the inverse of their column matrix, in the output basis $(C_k/5,S_k/5)$. This again implements the desired mixed target, with the DC unit compensating the constant contributions. The inverse rows in the two orbits are respectively $(1,-3/4),(0,5/4)$ and $(-5/6,-5/8),(5/6,-5/8)$.

The normalized nonconstant input tables have squared norm $40$, and the two constant tables contribute $5/2$. Orthogonality of the output harmonics gives squared output norm $3433/1440$ including the DC unit. Thus the total squared norm is $64633/1440<451/10=\|w^F\|^2$. The checker rescales the three pairs containing $\sqrt5$ to rational Fourier coefficients as before, verifies every exact output coefficient, and computes rank $101$ over $\mathbb Q(i)$.

## A quadratic normal obstruction at the rank-102 fit

Write $F$ for the residual map of the twice-rotated rank-$102$ fit and $J=dF$. The checker also reduces the Jacobian modulo $101$ via $i\mapsto10$, using $10^2=-1$ in that field. Both the exact and modular rank are $102$. Consequently every modular null vector of $J$ or $J^\top$ lifts to an exact null vector localized at this prime ideal. Indeed, choose a maximal-rank pivot minor invertible modulo the prime and solve for the pivot coordinates in terms of the free coordinates both before and after reduction.

For two computed right-null vectors and a left-null vector $(x,y,\eta)$ over this field, the checker computes the matrix of $\eta\cdot d^2 F$ on their span. It is
$$
\begin{pmatrix}0&75\\75&0\end{pmatrix}\pmod{101}
$$
and has determinant $31$ modulo $101$. The lifts therefore certify a nonzero minor of the normal Hessian in characteristic zero. In particular some real $\eta\in\ker J^\top$ has restriction of $\eta\cdot d^2F$ to $\ker J$ of rank at least two. Otherwise the polynomial minors in real nullspace coordinates would vanish identically and would still vanish after complexification.

Use the implicit function theorem to take $102$ independent residual components as local coordinates $z$. The other coordinates at fixed $z=0$ have tangent space $\ker J$. The scalar residual $\eta\cdot F$ has zero differential at the center, so its Hessian transverse to $z$ in the new coordinates is the restriction just checked. Choose two coordinates for a nondegenerate two-dimensional restriction. By the Morse lemma with parameters, after a smooth local change in those two coordinates the scalar residual is the sum of a nondegenerate two-variable quadratic form and a function of the other coordinates. A strip of width $O(\sqrt\varepsilon)$ in the value of this quadratic has area $O(\sqrt\varepsilon\log(1/\varepsilon))$ in a fixed bounded set, uniformly in the additive shift. For a definite quadratic this follows from annulus area. For an indefinite quadratic take coordinates with quadratic part $uv$, condition on $u$, and bound the interval length in $v$ by $O(\min(1,\sqrt\varepsilon/|u|))$.

The loss sublevel also bounds each of the first $102$ residual coordinates in an interval of size $O(\sqrt\varepsilon)$. Smooth local coordinate changes have bounded Jacobian on a smaller neighborhood. Multiplying both bounds thus gives volume $O(\varepsilon^{51.5}\log(1/\varepsilon))$, and hence $\lambda\ge51.5$ at this example.

Run `python -B NeuralNetworkResearch/MAIS-O6/verify_single_frequency_rank_counterexample.py` from the repository root.
