# Reciprocal row certificates on activation intervals

For every
$$
q=1-S\ \in\ [89/500,19/20],
$$
the three-feature frontier at the first planar cap is exactly the optimized [symmetric equilateral value](EQUILATERAL-ALL-SPARSITIES.md):
$$
P_{3,2,1-q}(1/2)=q-3A(q).
$$
Every optimizer at this cap has the all-negative equilateral Gram geometry and equal column lengths and biases, up to relabeling and orthogonal transformations.

There is a common $\delta>0$ such that the same three-feature conclusion holds throughout the certified activation intervals and $1/2\le c\le1/2+\delta$. The [full angular Hessian](EQUILATERAL-LOCAL-STABILITY.md) is positive definite after removing rotations for every interior activation. Its strictness gives a neighborhood of each symmetric stationary point on which that point is the unique local minimum. If no common $\delta$ existed, there would be a sequence of nonequilateral global optimizers with caps tending to $1/2$ and activations in the certified compact set. The [uniform compact search bound](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) gives a convergent subsequence with activation in this set. Its limit must be the unique equilateral optimizer at that activation, contradicting uniform strict local minimality in a neighborhood of the limit. By taking $\delta<1/\sqrt2-1/2$, the corresponding five-feature value is $2v+q-3A(q)$, where $v=q/3-q^2/4$ is the variance and projective packing limits the number of represented features to three.

The proof extends the [reciprocal row method at fixed activation probabilities](MIDDLE-FIRST-CAP.md) to activation intervals with the optimal symmetric offset in either hinge chamber. The comparison makes no symmetry assumption on the optimizer.

Using a [row-efficiency potential instead](ROW-EFFICIENCY-FRONTIER.md) gives the exact three-feature frontier for every cap on a further activation interval.

## Moving reference and ratio bounds

For the score $X-uY-vZ+B$, let $H$ and $C$ be the same squared and target cross moments as in the fixed-activation proof. They are rational functions of $(q,u,v,B)$ both in the lower chamber $0<B<\min(u,v)$ and in the upper chamber $\max(u,v)<B<u+v$, with $1+B>u+v$ in both. In the upper chamber, integrating the positive-part moment of the intercept $B-uY-vZ$ on a single active partner subtracts the terminal power at $B-u$ or $B-v$. Integrating on two active partners subtracts both terminal powers. At $u=v=1/2$ let $\beta_*(q)$ be the unique symmetric optimum. For each rational subinterval $I$ of activation probabilities, the driver isolates $\beta_*$ at its midpoint and brackets the moving root on all of $I$. It tests the signs of $2C_BH-CH_B$ at the bias endpoints by exact polynomial interval evaluation.

Write $G=C^2/H$, $A(q)=G(q,1/2,1/2,\beta_*(q))$, and $\kappa(q)=G_u(q,1/2,1/2,\beta_*(q))/2$. Implicit differentiation of the bias equation gives bounds for $\beta_*'$ and hence for $A'=G_q$ and $\kappa'=(G_{uq}+G_{uB}\beta_*')/2$. Each needed rational derivative is enclosed after shifting its numerator and denominator to the center activation and bias. These derivative bounds give correlated enclosures for the tangent coefficients and the trial loss $q-3A(q)$ on $I$. Comparing this loss with the sharp [conditional own-row bound](MIDDLE-FIRST-CAP.md#the-first-cap-and-compact-ratios) proves compact ratio bounds for all competitors that can attain the trial, uniformly in $q\in I$.

## Local and exterior covers

Use the rational potential $p(u)=(4u^2-1)/(4u^2+1)$ and set
$$
T(q,u,v)=A(q)+\kappa(q)[p(u)+p(v)],\qquad M=T H-C^2.
$$
On a convex local box in $(u,v,B)$ the driver verifies the hinge inequalities and containment of the moving equilateral reference. The Node checker then verifies positive definiteness of the three-variable Hessian of $M$ on an interval cover of this box at every activation in $I$. It evaluates the exact moment derivative polynomials in shifted coordinates. At $(1/2,1/2,\beta_*(q))$ both $M$ and its three-variable gradient vanish for every $q$, so the local certificate gives strict positivity elsewhere in the box.

The upper-chamber check and the optional `--polynomial-local` check in the lower chamber clear the denominators first, multiplying $M$ by the positive factor $(uv)^2(1+4u^2)(1+4v^2)$. The resulting polynomial and its gradient still vanish at the reference. Its Hessian coefficients are combined with interval bounds on $A$ and $\kappa$ before evaluating the polynomial on a box. This preserves cancellations across the two moment terms.

The optional rational `--local-bias-slope` uses the directions $(1,-1,0)$, $(1,1,r)$ and $(0,0,1)$ for input slope $r$ in the cleared Hessian. This invertible change of basis makes a narrow bias direction easier to enclose.

With `--upper-hinge --tilted-local` the slope also changes the convex local domain. The box uses coordinates $(u,v,B-r(u+v-1)/2)$. The transformed Hessian uses the congruence above and substitutes the tilted bias into its centered coefficients. Affine interval bounds check the hinge inequalities on the entire tilted box. The exterior checker omits a box only if its transformed interval bounds lie inside the certified local domain.

The `--cross-hinge` mode encloses the moving bias on both sides of $1/2$. In the local ratio box it uses a separate polynomial for each sign pair of $B-u$ and $B-v$. The correction terms join with continuous second derivatives because their positive-part powers have exponent at least three. Each interval box certifies every chamber it can intersect. This covers the crossing within the stated activation interval.

At low activation the `--extend-own-hinge` mode enlarges the local box while keeping $0<B<\min(u,v)$. Put $D=B-uY-vZ$. When the own input is active, the existing polynomial moment expressions conditional on $D$ are
$$
H_1^{\mathrm{pol}}(D)=\frac{(1+D)^3-(D_+)^3}{3},\qquad
C_1^{\mathrm{pol}}(D)=\frac13+\frac D2-\frac{D^3-(D_+)^3}{6}.
$$
They are exact for $D\ge-1$. At $D=-1-s$ with $s>0$, the prediction is zero for every own input in $[0,1]$, while these expressions are $-s^3/3$ and $s^2/2+s^3/6$, respectively. The moments on the inactive own-input support still use the exact lower-chamber formula. Averaging gives $H^{\mathrm{pol}}\le H$ and $C^{\mathrm{pol}}\ge C\ge0$ even across $1+B=u+v$. Both checkers bound $T$ by a strictly positive interval over the local box. Therefore $T H-C^2\ge T H^{\mathrm{pol}}-(C^{\mathrm{pol}})^2$. The cleared polynomial agrees with the true difference near the moving reference, where it and its gradient vanish. Its positive definite Hessian proves the local inequality throughout the box, including where the own input lies entirely below its hinge.

For the exterior row cover, the partner variables have atoms at zero or one after reflection, as in the fixed-activation proof. The script excludes vanishing and affine scores separately. It then bisects the ratio and offset box. At each box midpoint in $(u,v,B)$ it first evaluates $M$ at the center activation and subtracts an upper bound on the possible change over $I$. The derivative used for this step is
$$
M_q=\bigl[A'+\kappa'(p(u)+p(v))\bigr]H
     +T H_q-2 C C_q .
$$
The conditional moment derivatives $H_q,C_q$ only differentiate the support probabilities. Centering this step at a common activation preserves cancellation between the changing row moments and the changing tangent. The remaining variation in $(u,v,B)$ is bounded by the midpoint gradient and the global Taylor remainder from the fixed-activation proof.

A row with a positive partner coefficient can also be bounded by the all-negative row when the [centered sign comparison](SIGN-COMPARISON.md) applies. In reflected-atom coordinates the all-negative raw offset is $B_0=B-S(p_Au+p_Bv)$, where $p_A,p_B\in\{0,1\}$ are the atom locations. If $B_0\ge u+v-1$, the all-negative row gain is at least as large. A mixed row cannot give equality at the equilateral reference, because there $u+v-1<\beta_*(q)<u+v$ makes the sign replacement strict. The remaining mixed and positive cases are checked directly. These comparisons prove $M\ge0$, with the same equality case as for a fixed activation.

For tied weights, $u_{ij}u_{ji}=1/4$ and $p(u_{ij})+p(u_{ji})=0$. The row inequalities therefore sum to the equilateral loss bound, attained by the symmetric model.

The optional `--nonnegative-offset` starts the exterior comparison at $B=0$. The [profiled gain monotonicity](SIGN-COMPARISON.md#a-nonnegative-offset-for-the-profiled-row) extends the bound to negative offsets for every reflected-atom pattern.

## Verified covers

| Activation interval | Accepted rational subintervals |
| --- | ---: |
| $[89/500,19/100]$ | 50 |
| $[19/100,1/5]$ | 164 |
| $[1/5,6/25]$ | 460 |
| $[6/25,13/50]$ | 88 |
| $[13/50,29/100]$ | 133 |
| $[29/100,7/20]$ | 157 |
| $[7/20,49/100]$ | 216 |
| $[49/100,51/100]$ | 11 |
| $[51/100,27/50]$ | 32 |
| $[27/50,3/5]$ | 93 |
| $[3/5,31/50]$ | 62 |
| $[3/5,17/25]$ | 199 |
| $[17/25,37/50]$ | 128 |
| $[37/50,19/25]$ | 98 |
| $[19/25,77147/100000]$ | 24 |
| $[77147/100000,77151/100000]$ | 1 |
| $[77151/100000,4/5]$ | 59 |
| $[4/5,18169823/20500000]$ | 279 |
| $[18169823/20500000,89999/100000]$ | 28 |
| $[88999/100000,89001/100000]$ | 1 |
| $[89999/100000,90001/100000]$ | 1 |
| $[90001/100000,93/100]$ | 97 |
| $[93/100,19/20]$ | 164 |

The adaptive driver splits an activation subinterval if a comparison cannot be certified with its current enclosures. A cover is accepted only after every subinterval passes, including its endpoints. Floating-point midpoint proposals are enclosed by the directed interval arithmetic before use.

The $[89999/100000,90001/100000]$ cover also replays as one slab with `--upper-hinge --nonnegative-offset --local-bias-slope 9/5`.

For the cover starting at $4/5$, the `--prefix-end` option preserves the original activation grid and polynomial center and replays the certified initial slabs. Its endpoint must lie on that grid. The tilted-box mode verifies the continuation to $0.89999$ and the overlapping cover centered at $0.89$.

Run the following from the repository root with SymPy and Node.js available. The optional worker count controls parallel subinterval checks.

```text
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.178 0.19 --extend-own-hinge --nonnegative-offset --width 1/4096 --jobs 1
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.19 0.20 --polynomial-local --width 1/4096 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.20 0.24 --polynomial-local --width 1/1536 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.24 0.26 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.26 0.29 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.29 0.35 --polynomial-local --width 1/1536 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.35 0.49 --polynomial-local --width 1/1536 --jobs 5
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.49 0.51 --jobs 5
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.51 0.54 --polynomial-local --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.54 0.60 --polynomial-local --width 1/1536 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.60 0.62 --local-bias-slope 1 --width 1/1536 --jobs 2
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.60 0.68 --polynomial-local --width 1/1536 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.68 0.74 --local-bias-slope 4/3 --width 1/1536 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.74 0.76 --polynomial-local --width 1/2048 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.76 0.77147 --cross-hinge --local-bias-slope 4/3 --width 1/2048 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.77147 0.77151 --cross-hinge
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.77151 0.80 --cross-hinge --local-bias-slope 4/3 --width 1/2048 --jobs 3
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.80 0.89999 --prefix-end 18169823/20500000 --upper-hinge --local-bias-slope 4/3 --width 1/2048 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 18169823/20500000 0.89999 --upper-hinge --nonnegative-offset --local-bias-slope 9/5 --tilted-local --width 1/2048 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.88999 0.89001 --upper-hinge --nonnegative-offset --local-bias-slope 9/5 --tilted-local
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.89999 0.90001 --upper-hinge
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.90001 0.93 --upper-hinge --nonnegative-offset --local-bias-slope 37/20 --tilted-local --width 1/2048 --jobs 4
python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py 0.93 0.95 --upper-hinge --nonnegative-offset --local-bias-slope 19/10 --width 1/2048 --jobs 3
```
