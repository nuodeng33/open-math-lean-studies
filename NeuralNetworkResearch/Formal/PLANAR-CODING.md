# Lean certificate for the MAIS O45 planar singleton gain

[MAISPlanarCoding.lean](MAISPlanarCoding.lean) formalizes the singleton calculation in [§2 of the planar recovery proof](../MAIS-O45/PLANAR-RECOVERY.md#2-the-single-atom-optimum-and-occupancy-of-all-four-quadrants). It uses real interval integrals, the original sparse-uniform coordinate expectations, and the scalar nonnegative coding objective.

| Lean theorem | Checked statement |
| --- | --- |
| `coefficientGain_max`, `rayGain_max` | For a unit ray, the gain at coefficient $t\ge0$ is $2tm-t^2$, where $m$ is the dot product with the input minus $\tau$. The coefficient $\max(0,m)$ attains the maximum gain $\max(0,m)^2$. |
| `differenceExpectation_eq_sparsePair`, `expectedRayGain_eq_sparseCoordinates` | The coordinate-difference expectation comes from two independent sparse-uniform coordinates. Its zero atom has weight $s^2$, and each half has density $(1-s)(1-(1-s)x)$ at displacement $x\in[0,1]$. The gain expectation composes two such differences and equals the expectation over the four original coordinates. |
| `rayGain_zero_of_nonpos_coordinate`, `expectedRayGain_eq_cornerGain` | At $\tau\ge1$, a ray with both coordinates in $[0,1]$ has no gain outside its open quadrant. This includes the axis atoms. Reflection yields the double integral in corner deficits. |
| `expectedRayGain_formula` | Evaluates the actual clipped integral. For $c=\max(0,a+b-\tau)$, $k=ab$ and $q=1-s$, the result is $q^2[s^2c^4/(12k)+sq(a+b)c^5/(60k^2)+q^2c^6/(360k^2)]$. Inactive rays contribute zero, including the axis rays where $k=0$. |
| `expectedRayGain_eq_activeGain`, `activeGain_strictMonoOn` | For an active positive-quadrant unit ray, the gain depends only on $p=a+b$ and is strictly increasing for $p>\tau$ when $0<s<1$ and $\tau\ge1$. |
| `expectedRayGain_lt_diagonal`, `expectedRayGain_optimal_unit` | For $0<s<1$ and $1\le\tau<\sqrt2$, the singleton optimum in the positive quadrant is the diagonal. On the entire unit circle the maximum is attained exactly when $\lvert a\rvert=\lvert b\rvert$, at the four signed diagonals. |

The integration splits each clipped interval at its affine zero and evaluates weighted monomial integrals. The two kernels used in the monotonicity argument have positive derivatives, with numerator factors $4(p^2-1)-2p(p-\tau)$ and $5(p^2-1)-4p(p-\tau)$.

The dictionary-level conclusions in the planar proof still use its classical KKT, quadrant-separation and deletion arguments. These give occupancy of the four quadrants and four-atom dictionary uniqueness. The angular perturbation, seven-atom transition and eventual recovery arguments also remain in the planar proof.

[Lean verification and axiom report](verification-planar-coding.txt).
