# Local stability of the planar equilateral model at every sparsity

The [symmetric equilateral profile](EQUILATERAL-ALL-SPARSITIES.md) determines a common squared length and normalized bias for every $0<S<1$. At this model, both statements below hold for every such sparsity.

- The reciprocal-ratio upper bound for the profiled all-negative row is locally strict away from the symmetric row.
- The Hessian of the full three-feature loss is positive definite after removing the common rotation, including both free directions of angular variation.

In particular, the equilateral branch is a strict local minimum even before imposing the coherence cap. If it is the unique global optimizer at the first cap for a given sparsity, this local curvature also gives a nonempty plateau rectangle about that sparsity and the first cap. The argument does not by itself establish the needed global comparison at every sparsity.

## 1. Reciprocal-ratio tangent

Write $q=1-S$. For an all-negative row use the score $R=X-uY-vZ+\beta$ with normalized off magnitudes $u,v$, and set $H=\mathbb E R_+^2$, $C=\mathbb E[X R_+]$, $F=C^2/H$. Let $\beta_*(q)$ be the profile offset at $u=v=1/2$ and write $A=F(1/2,1/2,\beta_*)$. Use the potential
$$
p(t)=\frac{4t^2-1}{4t^2+1}.
$$
It satisfies $p(1/(4t))=-p(t)$, so the two terms on any edge cancel at a simplex line frame when amplitudes are tied. Set $\kappa=F_u(1/2,1/2,\beta_*)/2$. The local tangent difference is
$$
\Phi(u,v,\beta)=A+\kappa[p(u)+p(v)]-F(u,v,\beta).
$$
The first derivatives vanish at the symmetric row since $p'(1/2)=2$ and $F_\beta=0$. The Hessian there has an antisymmetric eigenvalue in $(u,v)$ and a two-dimensional symmetric block coupled to $\beta$. In a basis of unit antisymmetric and symmetric directions their signs are determined by
$$
\begin{aligned}
J&=-2F_u-F_{uu}+F_{uv},\
M&=\begin{pmatrix}
-2F_u-F_{uu}-F_{uv} & -\sqrt2 F_{u\beta}\\
-\sqrt2 F_{u\beta} & -F_{\beta\beta}
\end{pmatrix}.
\end{aligned}
$$
The [verifier](verify_equilateral_tangent.py) checks $J>0$ and $M\succ0$ uniformly along the offset branch. To clear denominators it bounds $H^3 J$ and the entries of $H^3 M$. Strict local positivity follows from the Hessian and the exact vanishing at the symmetric row.

## 2. Full local angular curvature

Write the row loss as $q/3-2a_i C+a_i^2H$, with $a_i$ its squared length and $u_{ij}=\rho_{ij}s_j/s_i$, where $s_i=\sqrt{a_i}$. In a neighborhood of the oriented simplex $\rho_{ij}=-\cos\phi_{ij}>0$, with $\phi_{ij}$ the gap on the corresponding edge. The three gaps sum to $2\pi$. The coordinate sets for log norms, normalized biases and gaps indexed by their opposite vertices are permuted by the triangle symmetries. A bilinear block invariant under every permutation has constant diagonal entries and constant off-diagonal entries. It therefore splits into the common direction and its two-dimensional orthogonal complement. There is no common gap variation.

On the common length and bias directions the statement follows from the scalar profile. The amplitude square has positive coefficient $H$. The offset maximum is simple on each open chamber, since Descartes' rule gives exactly one positive root with multiplicity. At the chamber crossing the first nonconstant coefficient of the upper transformed derivative is negative, so the bias derivative again has negative slope. This gives strict positivity of the Hessian in the two common directions after profiling the amplitude.

On the orthogonal complement, it suffices to use $(1,-1,0)$ in each of the three coordinate types. Denote their velocity components on column $i$ by $X_i$ in log norm, $B_i$ in normalized bias, and $D_i/\sqrt3$ for the gap opposite that column. For the edge $ij$ with opposite vertex $k$, at the symmetric model
$$
\dot u_{ij}=(X_j-X_i+D_k)/2,\qquad
\ddot u_{ij}=(X_j-X_i)^2/2+(X_j-X_i)D_k-D_k^2/6 .
$$
Also $\dot a_i=2a_i X_i$, and the $\ddot a_i$ term vanishes in the second variation because the amplitude is optimized. Substitution into the exact row loss produces a three-variable quadratic form. The verifier checks the three positive principal minors of its matrix after multiplying by $H^2$ and removing powers of $q$. This proves positivity on both copies of the orthogonal-complement directions, completing the local Hessian check.

## 3. Interval coverage through the bias crossing

The conditional moment polynomials are differentiated in $u,v,\beta$ before setting $u=v=1/2$. The two bias chambers are the same as in the scalar profile. Their second derivatives extend across $\beta=1/2$ at the symmetric ratios: the square moment of an off-target singleton is a truncated cubic, the mixed moment for supports with an active own and another uniform has degree at least three, and the own singleton has no vertex at this offset.

In the interval calculation use $\beta=q^2 z$ and divide out the vanishing powers of $q$ in the exact polynomials. On each dyadic $q$ interval, numerical bisection only proposes the offset bracket. The exact outward bounds on $2C_\beta H-CH_\beta$ at the bracket endpoints certify that it contains the scalar offset root. When a bracket may straddle the bias chamber boundary, both moment formulas are checked. Interval principal-minor bounds on the entire bracket certify curvature; unresolved intervals are bisected in $q$. No local conclusion is inferred from plotting the derivative or sampling sparsities.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent.py` from the repository root.

For a segmented replay, the same command accepts `--activation-range LO HI` with rational endpoints. The checked ranges and numbers of accepted intervals were as follows.

| Activation range | Intervals |
| --- | ---: |
| $[0,1/2]$ | 44 |
| $[1/2,5/8]$ | 1693 |
| $[5/8,3/4]$ | 639 |
| $[3/4,13/16]$ | 256 |
| $[13/16,7/8]$ | 448 |
| $[7/8,15/16]$ | 606 |
| $[15/16,31/32]$ | 512 |
| $[31/32,1]$ | 399 |

## Local stability when additional columns are allowed

For $m>3$, pad the optimized planar equilateral encoder with zero columns and give those rows their mean bias. There is a unique activation $\bar q\in(0.91829148,0.91829149)$ separating a strict unconstrained local minimum modulo rotations for $0<q<\bar q$ from a point with a decreasing quadratic direction for $\bar q<q<1$. In the unstable range that direction is feasible at every cap $c\ge\sqrt3/2$. These conclusions concern the padded equilateral model at fixed sparsity.

Write $a=C/H$ for the common optimal squared length, with moments evaluated at the symmetric normalized bias $\beta_*(q)$. Use $\mu=q/2$ and $v=q/3-q^2/4$. A new column $z_j$ contributes $G_{ij}=W_i\cdot z_j$ to each active row. Absorb $\mu G_{ij}$ into the bias coordinates so the added inputs are centered. Their linear contribution averages to zero. In an active row, their second-order contribution is
$$
\frac{v}{2}\ell_{bb}\sum_{j>3}(W_i\cdot z_j)^2,
\qquad \ell_{bb}=H_{\beta\beta}-2C_{\beta\beta}/a .
$$
Here $\ell_{bb}$ is the original row loss curvature in the raw bias $b=a\beta$ at fixed $a$ and fixed ratios. The conditional moment formulas are twice continuously differentiable around the reference, including the bias hinge at $\beta=1/2$. Independence of the new inputs gives the variance in this expansion. Centering removes mixed second-order terms between the active parameters and new columns.

The new rows are uniformly unclipped in a neighborhood of the padded model since their base prediction is the positive constant $\mu$. Write $\eta_j$ for their centered mean prediction error. Their squared losses are $v(1-G_{jj})^2+v\sum_{i\ne j}G_{ij}^2+\eta_j^2$. The terms from interactions between new columns are fourth order in their lengths. Since $\sum_{i=1}^3W_iW_i^\top=(3a/2)\operatorname{Id}$ at the base, the quadratic contribution of each new column and centered bias is
$$
v\,B(q)\|z_j\|^2+\eta_j^2,\qquad
B(q)=\frac32\bigl[a(1+H_{\beta\beta}/2)-C_{\beta\beta}\bigr]-2 .
$$
With the active Hessian proved above, positivity of $B$ gives the strict local minimum modulo rotations. A negative $B$ gives a decreasing direction by activating one new column. Choosing its line midway between consecutive equilateral projective lines makes its maximum normalized correlation $\cos(\pi/6)=\sqrt3/2$.

For the stability transition, the [exact profile checker](verify_equilateral_profile.py) eliminates $\beta$ between $2C_\beta H-CH_\beta=0$ and
$$
3C(1+H_{\beta\beta}/2)-3HC_{\beta\beta}-4H=0.
$$
The second polynomial equals $2HB$. In the lower bias chamber, the only interior resultant roots lie in $(0.57361870,0.57361873)$ and $(0.89859673,0.89859675)$. The second is outside that chamber's activation range. On the first bracket the stationary bias lies in $(0.2568,0.2570)$ and the second polynomial is strictly positive there, by rational Bernstein bounds. Hence $B$ has no zero in the lower chamber and its sign is positive. In the upper bias chamber the only interior resultant roots lie in $(0.72012310,0.72012313)$ and $(0.91829148,0.91829149)$. The first is outside that chamber's activation range. At $q=4/5$ and $q=19/20$ the respective signs are positive and negative, by the same root and curvature bounds. Continuity of the moment derivatives across the bias crossing and of the stationary profile gives exactly one sign transition, in the stated bracket.

At the transition itself the padded model is still unstable when $c>\sqrt3/2$. Keep the original three columns and their centered intercepts fixed and take one new column $z=\tau v_*$ with a fixed unit direction $v_*$. The new row's loss has no cubic term. The sum of the active rows' cubic terms is
$$
\frac{\tau^3}{6}\,\frac{q(1-q)^2}{4}\,\ell_{bbb}
   \sum_{i=1}^3 (W_i\cdot v_*)^3,\qquad
\ell_{bbb}=H_{\beta\beta\beta}/a-2C_{\beta\beta\beta}/a^2.
$$
Here $q(1-q)^2/4$ is the third centered moment of an input. At $\bar q$ the stationary bias is bracketed in $(0.66010,0.66011)$ in the upper chamber. The profile checker proves $C H_{\beta\beta\beta}-2H C_{\beta\beta\beta}>0$ on that bracket, so $\ell_{bbb}>0$. For three equally spaced oriented columns, the cubic sum is $(3a^{3/2}/4)\cos(3\theta)$, where $\theta$ is the angle measured from the first column. At any $c>\sqrt3/2$ one can perturb a midpoint direction to get a nonzero cubic sum while staying feasible. Reversing the direction if needed makes the cubic negative. The second variation is zero at $\bar q$, so this decreases the loss. At $c=\sqrt3/2$ the midpoint directions give zero cubic coefficient. For any fixed $c>\sqrt3/2$, the lower-loss perturbation at $\bar q$ also beats the padded model throughout some interval immediately below $\bar q$ by continuity, where the padded model remains a strict local minimum.

### The quartic test at the threshold cap

At $q=\bar q$ and $c=\sqrt3/2$, the padded model is a strict constrained local minimum modulo rotations for any $m>3$. To prove this, fix the rotation of the first old column and write $\delta$ for the eight active parameter changes. Each feasible new line lies in one of the three old projective gaps. Its distance from the corresponding unperturbed midpoint is $O(\|\delta\|)$ because it has to be at least $\pi/6$ from both neighboring old lines. For sufficiently small $\delta$ there is at most one new line in each gap. Write $\eta_j$ for the squared length of its new column at midpoint $j$, set to zero if the gap is unoccupied. The cubic terms are $O(\|\delta\|\sum_j\eta_j^{3/2})=o(\|\delta\|^2+\|\eta\|^2)$, since the cubic coefficient vanishes at every midpoint.

Profile the new row biases by their centered means. Write $H_{\rm old}$ for the eight-variable active Hessian and $g_j$ for the derivative, in those variables, of the coefficient of $\eta_j$ in the loss. With the midpoint angle fixed to $\theta_*$, this coefficient at nearby active parameters is
$$
v\left[\sum_{i=1}^3\cos^2(\theta_i-\theta_*)\bigl(a_i(1+H_{i,\beta\beta}/2)-C_{i,\beta\beta}\bigr)-2\right].
$$
Its angle derivative with respect to $\theta_*$ vanishes at the base by isotropy, so replacing the perturbed new line by the unperturbed midpoint gives the same mixed term $\delta^\top g_j\eta_j$. Let $A_4=H_{\beta\beta\beta\beta}-2C_{\beta\beta\beta\beta}/a$ and let $\mu_4$ be the fourth centered moment. At the midpoints the pure coefficients of $\eta_j^2$ and $\eta_i\eta_j$ for $i\ne j$ are respectively
$$
K_{\rm self}=v+\frac3{64}\mu_4 A_4,\qquad
K_{\rm cross}=\frac v2+\frac9{64}v^2 A_4 .
$$
The first terms are from the active slope on each new row and the new-row pair interference at normalized correlation $1/2$. The second terms follow from the fourth moments of centered independent nuisances: the sum over old rows of the fourth powers of the directional inner products is $9a^2/8$, and of the squared products for two distinct midpoints is $9a^2/16$. The raw bias fourth derivative is $A_4/a^2$.

The exact checker forms the symmetric matrix on $(\delta,\eta)$ with upper block $H_{\rm old}$, columns $g_j$ in the mixed block, and lower block with diagonal $2K_{\rm self}$ and off-diagonal $K_{\rm cross}$. Rational interval LDL decomposition proves it positive definite over the isolating box for $(\bar q,\beta_*)$. This quadratic form controls the second and fourth orders uniformly over the three possible midpoint directions. The remaining loss terms are $o(\|\delta\|^2+\|\eta\|^2)$, and deviations of the new row biases from their profiled means add nonnegative squares. This proves the strict constrained local minimum.
