# A high-width counterexample to MAIS-O6

**Theorem.** The [MAIS-O6 conjecture](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md) is false at $p=5$ and every $H\ge250$. In the prescribed parameter ball, the minimum local learning coefficient is $125/2$. An explicit minimizer has two active mixed-frequency neurons whose aggregate contribution is zero.

The [numerical report of Iris Shi and Jess Hunt-Yates](https://github.com/Math-for-AI-Safety/MAIS/issues/21) concerns the separate width-nine case. The [exact width-eight constructions of Mitchell Owen](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666) and the [Lean statement by xrpd](https://github.com/cslib-community/cslib-frontier/pull/8874) remain relevant there. The high-width argument below uses the full $3pH$-dimensional parameter volume and the per-neuron definition of activity in that Lean statement. The [MAIS-A6 ceiling remark](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex#L2035-L2050) already gives regular fits by zero-output probes. The additional argument proves a matching lower bound at every exact fit and adds an explicit active mixed-frequency cancelling pair at a regular minimizer.

## 1. A uniform lower bound on the local coefficient

Fix $p$ and let $M=p^3$ be the dimension of the output tables. Write $F(w)\in\mathbb R^M$ for the network output and $T$ for the target. The loss is $K(w)=\|F(w)-T\|^2/(2p^2)$. In any axis-parallel parameter cube of side $2\rho>0$, equip the coordinates with independent uniform laws. The $H$ unit outputs are independent vectors whose sum is $F(w)$. The cube can have any center.

Consider one unit's characteristic function $\phi(\xi)$ for $\xi\in\mathbb R^M$. Choose $c,a_0,b_0$ so that $|\xi_{c,a_0,b_0}|\ge\|\xi\|/\sqrt M$. Integrating first in the output coefficient $V_c$ of this unit gives
$$
|\phi(\xi)|\le \mathbb E\min\{1,1/(\rho|Q(u,v)|)\},
\qquad Q(u,v)=\sum_{a,b}\xi_{c,a,b}(u_a+v_b)^2 .
$$
At $Q=0$ use the value one. This is the absolute-value bound on the integral of $e^{iV_cQ}$ over an interval. The other output coordinates contribute factors of modulus one before this integration.

Fix all table coordinates except $x=u_{a_0}$ and $y=v_{b_0}$. The quadratic part in these coordinates is $A x^2+B y^2+2Dxy$, where $D=\xi_{c,a_0,b_0}$. Along the directions $(1,1)$ and $(1,-1)$ the quadratic coefficients are $A+B+2D$ and $A+B-2D$. At least one has absolute value at least $2|D|$. Slice the two-coordinate box along that direction by using $(x,y)=(t,s\pm t)$. The change of variables has absolute determinant one, and the $s$ projection has length at most $4\rho$.

For any real quadratic with leading coefficient $d\ne0$, the set on the real line where its magnitude is at most $L$ has length at most $2\sqrt{2L/|d|}$. Complete the square to reduce it to $|(t-t_0)^2-h|\le L/|d|$. If $h\le L/|d|$ the interval lies within radius $\sqrt{2L/|d|}$ of $t_0$. If $h>L/|d|$, the length on each side is a difference of square roots, at most $\sqrt{2L/|d|}$. The [full one-dimensional estimate](../Formal/MAISO6QuadraticSlices.lean) is verified in Lean. Integrating it over $s$, dividing by the original box area and averaging over the held-fixed coordinates proves
$$
\Pr(|Q|\le L)\le C_{p,\rho}\sqrt{L/\|\xi\|}\qquad(L>0,\ \xi\ne0).
$$
To bound the characteristic function, split into $|Q|\le1/\rho$ and the shells $2^k/\rho<|Q|\le2^{k+1}/\rho$, $k\ge0$. On the $k$th shell the integrand is at most $2^{-k}$ and the shell probability is bounded by the last display with $L=2^{k+1}/\rho$. The resulting geometric series gives
$$
|\phi(\xi)|\le C'_{p,\rho}(1+\|\xi\|)^{-1/2} .
$$
The constants work for every unit and every cube center. The characteristic function $\Phi$ of the total output is the product of the $H$ factors. It is integrable on $\mathbb R^M$ when $H>2M$.

For completeness, the small-ball estimate follows directly by majorizing the radius-$r$ indicator centered at $T$ by $e^{1/2}\exp(-\|F-T\|^2/(2r^2))$. The Fourier integral of the Gaussian gives
$$
\Pr(\|F-T\|\le r)\le e^{1/2}(r/\sqrt{2\pi})^M\int_{\mathbb R^M}e^{-r^2\|\xi\|^2/2}|\Phi(\xi)|\,d\xi.
$$
The expectation and Gaussian integral can be interchanged since the Gaussian is integrable and the complex exponential has modulus one. If $H>2M$, drop the Gaussian factor for a uniform bound on the integral. If $H=2M$, keep the factor. Radial integration bounds the part at radii from one to $1/r$ by $O(\log(1/r))$. The part beyond $1/r$ is bounded uniformly by the change of variable $s=r\|\xi\|$ and the integral of $e^{-s^2/2}/s$ from one to infinity. The part at radii below one is bounded uniformly as well.

Returning from normalized cube probability to Lebesgue volume changes only the constant. A parameter ball of radius $\rho$ lies inside the cube of side $2\rho$ with the same center. Taking $r=p\sqrt{2\varepsilon}$ bounds the local sublevel volume at every exact fit by $O(\varepsilon^{M/2})$ if $H>2M$ and by $O(\varepsilon^{M/2}(1+\log(1/\varepsilon)))$ if $H=2M$. Under the [local volume definition in O6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O6.md), both prove $\lambda(w)\ge M/2$. The estimate covers points on the boundary of the prescribed norm ball, since the coefficient uses ambient parameter volume.

## 2. A regular exact fit with active mixed-frequency cancellation

Use $p=5$, $H\ge250$, and start with the original Fourier fit $w^F$ at width nine. Let $\eta=1/10$. Add one unit for each $(a_0,b_0)\in(\mathbb Z/5\mathbb Z)^2$ with tables $u_a=\eta\mathbf1_{a=a_0}$, $v_b=\eta\mathbf1_{b=b_0}$ and output column zero. Add two more units with equal tables $u_a=\eta\mathbf1_{a=0}$ and $v_b=0$, and opposite output columns $\eta e_0$ and $-\eta e_0$. Fill the remaining slots with zero parameters. The added outputs sum to zero, so this is an exact fit. Its squared norm is $\|w^F\|^2+54\eta^2=\|w^F\|^2+27/50<(1+\|w^F\|)^2$.

Each of the two canceling units individually has a nonzero contribution. Its left table has inner product $\eta$ with each of the two nonconstant cosine modes at $p=5$, since the table is supported at zero. The two frequency spaces and the constants are mutually orthogonal, so the table is in neither $\mathcal F_0+\mathcal F_1$ nor $\mathcal F_0+\mathcal F_2$. Both units are active and mixed-frequency under the original definition.

The derivatives in the output columns of the 25 zero-output units already span all $125$ output coordinates. To see this, omit their common factor $\eta^2$. The hidden output of unit $(a_0,b_0)$ is
$$
h_{a_0,b_0}(a,b)=\mathbf1_{a=a_0}+\mathbf1_{b=b_0}+2\mathbf1_{(a,b)=(a_0,b_0)} .
$$
If a coefficient matrix $X$ gives a zero linear combination of those functions, taking the matrix inner product of the combination with $X$ gives
$$
2\sum_{a,b}X_{ab}^2+\sum_a\Bigl(\sum_b X_{ab}\Bigr)^2+\sum_b\Bigl(\sum_a X_{ab}\Bigr)^2=0.
$$
Thus $X=0$ and the 25 functions form a basis. Differentiating an output column in an output-coordinate direction produces that coordinate times its hidden output, giving a surjective output derivative.

The [Lean readout module](../Formal/MAISO6SquareProbes.lean) checks an alternative explicit construction with two probe signs per input pair. The difference of the two square tables is $4\eta^2\mathbf1_{(a,b)=(a_0,b_0)}$. Using 50 probes and $\eta=1/20$ keeps the added squared norm at $104\eta^2=13/50$ and gives the same surjectivity.

The submersion theorem gives coordinates on a neighborhood of this exact fit in which the first $M$ coordinates are $F(w)-T$. The coordinate Jacobian is bounded above and below on smaller neighborhoods. In every sufficiently small parameter ball about the point, a product box in these coordinates yields sublevel volume $\Omega(\varepsilon^{M/2})$ by restricting those first coordinates to a ball of radius $p\sqrt{2\varepsilon}$ and holding the other coordinates in a fixed open box. Combined with the previous bound, the volume exponent is $M/2=125/2$. This exact fit therefore attains the minimum inside the prescribed norm ball and violates the proposed structure.

The same lower bound holds for any odd $p\ge3$ and $H\ge2p^3$. Together with the existing regular-fit upper bound, it gives $\lambda_{\min}(p,H;R)=p^3/2$ for every $R\ge R_p$ in that range. For $H>2p^3$ the uniform volume upper bound also excludes a positive power of $\log(1/\varepsilon)$ at every minimizing point. With the [MAIS-A6 local volume asymptotic](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex#L1734-L1742) the local multiplicity of every minimizer for $H>2p^3$ is therefore one. At $H=2p^3$ the log estimate gives multiplicity at most two. These statements evaluate the large-width regime in O63(b).

## 3. The first non-vacuous width

At $H=9$ a cancelling group with at least two active units could be removed to make a width at most seven fit, which the [O62 lower bound](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666) excludes for $p=5$. The high-width construction therefore uses a separate mechanism from the width-nine program.

For the width-nine upper bound, once a width-eight fit is known to have a $22$-dimensional smooth exact-fit submanifold through it, a tubular neighborhood of thickness $O(\sqrt\varepsilon)$ has volume $\Omega(\varepsilon^{49})$. The added zero unit can use a fixed box for its five output coordinates and its one input-shift direction. Restricting its nine effective input coordinates to size $O(\varepsilon^{1/4})$ makes the added prediction $O(\sqrt\varepsilon)$ at a volume cost $\varepsilon^{9/4}$. This is the [padding estimate from MAIS-A6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex), giving $\lambda\le51.25$ once the actual width-eight local geometry and norm are established. A Jacobian lower bound of $103$ at every exact fit whose active units are all single-frequency would imply $\lambda\ge103/2=51.5$ there, by applying the inverse function theorem to $103$ independent output coordinates. Both width-nine comparisons are independent obligations.
