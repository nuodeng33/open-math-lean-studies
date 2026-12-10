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
