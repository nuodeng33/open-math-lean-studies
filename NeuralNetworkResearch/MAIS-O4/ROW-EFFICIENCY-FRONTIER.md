# The three-feature frontier at every cap on intermediate activation intervals

Let $q=1-S$, $v=q/3-q^2/4$, and let $A(q)$ be the row gain of the [optimized symmetric equilateral model](EQUILATERAL-ALL-SPARSITIES.md). For every $q\in[0.73499,0.73501]\cup[0.73999,0.74001]$, the exact three-feature frontier is
$$
P_{3,2,1-q}(c)=
\begin{cases}
v & 0\le c<1/2,\\
q-3A(q) & 1/2\le c\le1.
\end{cases}
$$
Every optimizer on the upper cap interval is the common-length, common-bias equilateral model with negative off-diagonal Gram entries, up to permutation and an orthogonal transformation. Consequently $c^*(3,2,1-q)=1/2$. For five features on the same activation interval, the value is $3v$ below $1/2$ and $2v+q-3A(q)$ for $1/2\le c<1/\sqrt2$, by planar line packing.

## Summing the row inequalities

An optimizer stores all three columns, since the equilateral trial is strictly below the cost $v$ of dropping any column. Let $G$ be the Gram matrix and $\Pi$ the orthogonal projector onto its range. For each row put
$$
p_i=\frac{G_{ii}^2}{(G^2)_{ii}}=\frac{1}{1+u_i^2+v_i^2},
$$
where $u_i,v_i$ are the off magnitudes divided by $G_{ii}$. As $G\Pi=G$, the Cauchy–Schwarz inequality for row $i$ of $G$ and column $i$ of $\Pi$ gives $p_i\le\Pi_{ii}$. Thus $\sum_i p_i\le\operatorname{tr}\Pi\le2$. The [matrix rank inequality](../Formal/MAISO4RowEfficiency.lean) is checked in Lean and also handles zero rows.

For a row score with normalized own coefficient one, write $H$ for its square moment after rectification and $C$ for the target cross moment. Allowing an independent row amplitude gives gain $F=C^2/H$, with gain zero at $H=0$. At the equilateral reference $(u,v,B)=(1/2,1/2,\beta_*(q))$ and with both off signs negative, define
$$
K(q)=-\frac94 F_u(1/2,1/2,\beta_*(q))>0.
$$
The interval certificate proves for every row of a model that can tie or beat the equilateral trial
$$
F\le A(q)+K(q)\left(\frac{1}{1+u^2+v^2}-\frac23\right).
$$
The derivative factor is the reciprocal of $\partial_u(1+u^2+v^2)^{-1}=-4/9$ at $(1/2,1/2)$. Equality holds only at the all-negative equilateral row. Summing gives $\sum_i F_i\le3A(q)$. The equilateral model attains the bound with a shared amplitude. The strict row equality characterization forces the off magnitudes to be half the own coefficient in every row. Symmetry of the Gram matrix then forces a common length, and row equality fixes the bias. Below $c=1/2$ at most two planar lines can be represented, so the known two-feature optimum gives the remaining constant value.

## Replay

The [shared interval verifier](RECIPROCAL-Q-SLABS.md) uses a different potential in this mode. It derives the upper ratio bound from the conditional one-row length bounds and the cap bound one, and covers ratios starting at zero. It multiplies $TH-C^2$ by the positive factor $(uv)^2(1+u^2+v^2)$ in the local box, where $T$ is the right side of the row inequality. In the Hessian check it uses the directions $(1,-1,0)$, $(1,1,4/3)$ and $(0,0,1)$ to separate the two off-magnitude directions from the narrow bias direction. The polynomial and its first derivatives vanish at the moving reference. Positive definiteness makes the local comparison strict elsewhere.

The exterior test bounds the full two-variable Taylor remainder of $T$, including the mixed derivative. For scores that are everywhere affine, the gain is at most $(q/2)^2+v/(1+u^2+v^2)$ by affine regression. The verifier checks $A-2K/3>(q/2)^2$ and $K>v$, which imply strict dominance throughout the affine region. It checks the remaining all-negative and reflected-atom rows by interval subdivision and the [centered sign comparison](SIGN-COMPARISON.md).

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_equilateral_tangent_slab.py LO HI --row-efficiency` for each of the two activation intervals. Each replay certifies one activation slab.

| Activation interval | Local Hessian boxes | Atom pattern $(0,0)$ | Atom pattern $(0,1)$ | Atom pattern $(1,1)$ |
| --- | ---: | ---: | ---: | ---: |
| $[0.73499,0.73501]$ | 3 | 214,577 | 1,186,229 | 9,819,585 |
| $[0.73999,0.74001]$ | 1 | 219,991 | 1,184,079 | 9,430,851 |
