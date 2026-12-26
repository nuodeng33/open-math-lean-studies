# TR-03 | Independent AI source review of the off-top estimates

I found no issue with the four reviewed modules or the constants in their stated inequalities. This was a read-only source review against the project definitions. I did not run a Lean build or kernel replay for this review.

* **Quadrature** sums over every sign vector and adds twice the sign count at each coordinate axis. This is a positive rule for homogeneous fourth moments. Its total mass need not equal one. Pairings of two distinct indices contribute one sign count, the all-equal case contributes three, and odd multiplicities vanish. Symmetry and idempotence give the factor $\operatorname{tr}P(\operatorname{tr}P+2)$.
* **Direction** drops the normalized direction $Pz$ only when $z^\top Pz\ne0$. Multiplying through by this scalar handles the zero direction. A singular old principal block remains singular under the positive semidefinite decrease. In the invertible case the rank-one determinant identity leaves the residual quadratic form. The squared identity gives the factor $(\operatorname{tr}P-j)(\operatorname{tr}P-j+2)$ for the whole layer.
* **OffTop** starts at the imported top-layer inequality. Carrying from excess rank $e$ to $e+1$ multiplies the two adjacent layers by $(e+2)(e+4)$ and $(e+1)(e+3)$, respectively. The latter is strictly positive. This gives $(e+1)(e+3)L_{j-1}\le N(j+2)L_j$ at rank $j+e$ for every $j\ge1$.
* **OffCarry** preserves the excess under one-coordinate contraction. Zero singletons contribute zero energy. Summing over labels counts each minor by its size. For rank $m$ on $N=k+m$ labels the two successive multipliers are $3d$ and $8d$, and the complementary factors are $k+d$ and $k+d+1$. Thus for $1\le d<m$, two_layers gives
  $$
  24d^2L_{m-2}\le m(m-1)(k+d)(k+d+1)(d+2)^2L_m .
  $$
  In particular $m=2,d=1$ uses layer zero without a negative index.

These are unconditional inequalities for sums of squared principal minors of real orthogonal projections. The four modules alone do not establish the sharp asymptotic order of the original spectral minimax ratio.

SHA-256 prefixes in review order were 5614FAA97747, BF302931182C, 554985428370 and A975FF7A20FB.
