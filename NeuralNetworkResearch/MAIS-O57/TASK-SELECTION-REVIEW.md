# Referee assessment of the O57 coset circuits

The two perfect classifiers pass the checks below at the same decay
\(\lambda=5265/(84938\sqrt{2}\,120)\), width 128, and any fixed Gaussian scale \(\tau>0\). Their key sets are \(\{\mathrm{std}\}\) and \(\{\mathrm{std},\mathrm{sgn}\}\) for every sufficiently small positive threshold. Each has a full-dimensional open set of initial conditions from which every complete Clarke trajectory converges to it. The two additional circuits at \(\lambda=1/(100\sqrt{2}\,120)\) realize the suggested empirical key sets and have ties for the highest score. **All four endpoints with unused slots set to zero are saddles in the full width-128 parameter space.** The strict minima in this realization occur in the live-neuron subsystems. Section 4 gives explicit descending perturbations of the full systems. Positive splitting instead gives each predictor a full-width realization with a whole attracting neighborhood and a smooth manifold of local parameter minima. [All-live proof and elementary local convergence estimate](LIVE-REPLICATION.md).

I used the full-table loss with the single factor \(g^{-2}\), the Euclidean sum of squared coordinates in the penalty, output centering per input, and the quantifier over every measurable selection in the [agenda definitions](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A5/MAIS-A5.tex). The construction under review is [Positive-probability selection among accurate multiplication circuits](TASK-IMPROVING-SELECTION.md).

## 1. Unrestricted perturbations in the live subsystem

For a subgroup \(H\) of density \(q\), the cell indexed by \(A=xH,B=Hy\) has \(D=xHy\). Writing \(s=a^{-1}cb^{-1}\) makes the softmax error law \(\pi(s)\) independent of the input. With \((a,b)\) uniform on the rectangle, \(ab\) is uniform on \(D\). The predicted law averaged over the same rectangle is the translate of \(U s V\), where \(U,V\) are independent uniforms on \(H\) and independent of \(s\sim\pi\). These are conditional statements about all labels, including incorrect labels. The mass of the rectangle in the data distribution is \(q^2\).

For a live neuron let \(t>0\) be its active gate and \(z=tw\). The subspace \(T\) of vanishing mixed gates has only two input coordinates per neuron, given by the two values on \(A,B\). Their sum is \(t\). At fixed \(z\ne0\), minimizing over their difference and \(t\) gives the unique balanced lift of \(z\), with cost \(\sqrt{2g}\|z\|\). The convex effective objective is therefore CE plus \(\lambda\sqrt{2g}\sum\|z\|\), with each \(z\) ranging over **all** output vectors in \(\mathbb{R}^G\).

Let \(P=\pi(H)\). When the bi-average is uniform separately on \(H\) and its complement, the predicted-minus-true conditional vector, multiplied by \(q^2\), is
\[
-\frac{q(1-P)}{g(1-q)}(\mathbf1_D-q).
\]
Opposition by the norm subgradient at \(z=k(\mathbf1_D-q)\) gives \(1-P=\kappa d\sqrt{d-1}\), with \(d=1/q\) and \(\kappa=\sqrt2 g\lambda\). Strict convexity of log-sum-exp modulo constants and equality in the triangle inequality for each neuron imply that any competing minimizer must scale each candidate vector by a nonnegative factor and leave the centered score at each input unchanged. For each fixed input, translating the output variable to \(s\) turns the active vectors into the centered subgroup indicators. Their independence forces all active factors to equal one, and every cell occurs. This gives the unique effective optimum and hence a strict local minimum on \(T\).

Here is also a direct check on isolation and arbitrary off-face perturbations. Write \(l_m\) for each mixed preactivation, \(n=\theta-\operatorname{proj}_T\theta\), and \(D_m>0\) for the partial derivative of the data loss in that gate at the proposed point, including the data weight. The true label lies outside its output set, giving \(D_m=g^{-2}hL\pi(J_m)\). For the slope \(\alpha_m=q(1-P)/\pi(J_m)\), the mixed contribution before table averaging equals \(hLq(1-P)\). Summing the active and mixed terms, the data gradient in each input coordinate is \(\mp hLq^2(1-P)/g\), according to its block. Decay cancels it since \(Lq^2(1-P)=2g\lambda\). The free output derivative vanishes by the effective optimality relation. In particular the specified fractional gradients cancel, independently of whether that specific array of slopes is realizable as a chamber mixture.

For any incident smooth branch with binary choices \(\sigma_m\), its gradient at the candidate is consequently \(\sum_m D_m(\sigma_m-\alpha_m)\nabla l_m\). At \(\theta\) near the candidate, any branch contributing to the Clarke hull agrees with the sign of \(l_m(\theta)\) whenever this is nonzero. Finite branches and continuity give, for every such gradient and every convex combination \(v\) thereof,
\[
 \langle v,n\rangle\ \ge\ c\sum_m|l_m(\theta)|-o(1)\|n\|
 \ \ge\ (c'-o(1))\|n\|
\]
for fixed \(c,c'>0\). This uses \(0<\alpha_m<1\), \(l_m(\theta)=l_m(n)\), and injectivity of the mixed-form map on \(T^\perp\). Integrating along the segment from the projection to \(\theta\) gives strict growth away from the face. In particular a nearby Clarke critical point must lie on \(T\). The tangent projection of each branch gradient there is the derivative of the restricted objective. In the smooth coordinates given by \(z,t\) and the input difference, stationarity first enforces the balanced lift and then stationarity of the convex effective objective (all nearby \(z\)'s are nonzero). Its unique minimizer recovers the proposed point. Thus it is the only nearby critical point in the full live subsystem. This argument avoids assigning freely chosen independent slopes to a Clarke hull.

For every absolutely continuous path the derivative of a mixed preactivation vanishes almost everywhere on its zero set. At such regular times all incident branch gradients have the same pairing with the path velocity. The usual chain rule thus gives \(E'=-\|\dot\theta\|^2\) on every Clarke trajectory. Choose a small closed ball around the strict isolated minimum and start in its interior below its boundary minimum. Energy traps the whole trajectory. To see convergence directly, take any cluster times \(t_n\to\infty\). The kinetic energies on \([t_n,t_n+1]\) go to zero. There are regular \(s_n\) in those intervals with velocity going to zero, and Cauchy–Schwarz gives \(\|\theta(s_n)-\theta(t_n)\|\to0\). Closedness of the Clarke graph makes every cluster point critical, and only the proposed point is possible in the ball. This also proves convergence without requiring a rate or a choice rule at a tie.

## 2. Perfect classifiers and independent finite checks

The all-five circuit uses \(5\cdot25=125\) slots. The four-point-plus-parity circuit uses \(4\cdot25+4=104\). For point stabilizers there are two double cosets by double transitivity. For parity these are the two ordinary cosets. In the all-five circuit conjugation invariance makes the four incorrect one-sided coset masses equal. Their value \((1-P)/4\) exceeds \((1-P)/5\). The mean fraction of marked fixed points is strictly increasing in the tilt by positive variance, so the chosen common point tilt exists. The margin is at least twice its positive boost.

For the mixed circuit let \(R_4\) count marked fixed points. I expanded the weight \(2^{R_4}\) by subsets of required fixed points, keeping counts by parity. With \(n\) free symbols and \(r\) marked positions, the unsigned generating polynomial is \(\sum_{j=0}^r {r\choose j}(x-1)^j(n-j)!\). The signed sum over the remaining symbols vanishes whenever at least two can be freely permuted. With one forced non-diagonal image, the sign of the forced completion must also be retained. At \(x=2\), expansion and separate enumeration of the 120 permutations gave the following counts. Marked coordinates are 1 through 4.

| Condition | Even weight | Odd weight |
|---|---:|---:|
| All permutations | 131 | 130 |
| \(1\mapsto1\) | 50 | 48 |
| \(1\mapsto2\) | 19 | 19 |
| \(1\mapsto5\) | 24 | 25 |
| \(5\mapsto5\) | 35 | 30 |

Multiplying the two columns by 568 and 81 gives total 84,938, moved mass 52,650 for each marked point, and odd mass 10,530. The least incorrect point-coset numerator is 12,331, strictly above 10,530. Inversion symmetry covers the opposite one-sided cosets. Any nonidentity moves a marked point and cannot gain parity score over the identity, giving margin at least \(\log 2\). For linear independence of all five point indicators, compare identity with each transposition. With four marked indicators and parity, compare identity with each three-cycle and give the unmarked coefficient value zero. All three-term sums vanish, hence the point coefficients are equal and zero, then the parity coefficient vanishes.

The numerator of the agenda correlation contributed by one family, in normalized counting measure, equals \(kq\dim V_\rho^H\). Indeed \(abc^{-1}=as^{-1}a^{-1}\). This also checks the order of the nonabelian factors. For the five-point circuit the centered scores equal \(t\chi_{\rm std}(s)\), so the standard weight is exactly 1. For the four-point-plus-parity circuit put \(t=\log 2\), \(b=\log(568/81)\). Directly, \(\operatorname{Var}R_4=19/25\) and parity is orthogonal to each point indicator. The two positive weights are
\[
 \frac{4t/5}{\sqrt{19t^2/25+b^2/4}},\qquad
 \frac{b/2}{\sqrt{19t^2/25+b^2/4}}.
\]
All other character correlations vanish. This supplies a common fixed positive threshold interval independently of the Gaussian scale and of the trajectory selection.

## 3. Additional circuits at the second decay

The parity-plus-point and parity-plus-pair detectors use 29 and 104 slots. Uniform parity is independent of membership in the chosen point or pair stabilizer because both contain odd permutations. Every one-sided coset is parity balanced. For the pair stabilizer, rank three of the action means the complement need not be a single double coset. The required uniformity nevertheless holds here: averaging just the left parity multiplier inside that stabilizer averages the parity tilt to a constant, while membership in the stabilizer is preserved. The resulting density is constant on the complement. This explicitly checks the condition beyond the doubly transitive case.

The tilts \(49,36,21\) in exponentiated units imply respective subgroup masses \(49/50,9/10,7/10\), satisfying balance. The point and pair permutation representations have two and three irreducible constituents, respectively. In the pair action the ordered pairs of unordered pairs have three orbits by intersection size, hence the commutant has dimension three. The injective point-to-pair incidence map contributes the trivial and standard summands. The unused five dimensions form one new irreducible, whose partition is \((3,2)\) by the two-row permutation-module decomposition. Parity is linearly independent of each stabilizer indicator. Direct enumeration gives correct-label probabilities \(1764/24000=147/2000\) and \(1029/9000=343/3000\). The maximal-score sets have 12 and 6 labels at every input, respectively.

## 4. Full width, unused slots and probability

Each spare neuron started with all gates strictly negative follows exponential decay in every coordinate. All its inequalities stay strict at every finite time, so every Clarke trajectory decouples from the live subsystem. A product of these open chambers and the trapping open live set has positive Gaussian measure for any \(\tau>0\). For all starting points in a fixed such product, convergence with a strict spectral gap implies the stated key set eventually, and the simultaneous classification margins persist in the first pair. Fatou's lemma along every sequence of times tending to infinity gives the lower bound by the same Gaussian mass. The proof requires neither convergence of the full law nor exceptional cutoff values inside the stated open interval.

The unused zero neurons at the endpoint do allow strictly descending perturbations. In one empty slot add a balanced neuron on \(H\times H\) with output \(k(\mathbf1_H-q)\) on its rectangle. Its Euclidean parameter displacement is of order \(\sqrt k\), and the full energy change is
\[
 k\,[\kappa\sqrt{q(1-q)}-q^2(1-\pi(H))]+O(k^2).
\]
Thus \(1-\pi(H)>\kappa d\sqrt{d-1}\) suffices. The following choices give strict descent.

* At the all-five endpoint choose \(H=A_5\). At \(x=2\) the five-point tilt has fixed-coordinate mass \(130/326>32288/84938\), so its fitted tilt satisfies \(1<x<2\). The signed partition sum is \(5(x-1)^4+(x-1)^5<6\) and the unsigned sum is at least 120. Hence \(\pi(\text{odd})>19/40>2\kappa\).
* At the four-point-plus-parity endpoint choose \(H=\operatorname{Stab}(5)\). The table gives \(\pi(H)=22310/84938\), so \(1-\pi(H)>10\kappa\).
* For the parity-plus-point endpoint take a different point stabilizer. In the parity-plus-pair endpoint take the stabilizer of a point outside the pair. In the first case the chosen subgroup has mass \(5850/24000\), and in the second it has mass \(2600/9000\). Both masses are below \(1-10\kappa=9/10\). These counts also follow by conditioning on membership in the original stabilizer. Each intersection still contains odd permutations, so the parity tilt cancels within each joint cell.

The resulting lower-energy starts cannot converge to the designated endpoint under an energy-decreasing flow. Conversely, perturbing the input difference within a live factorization while fixing \(t,z\) strictly increases the energy. Full-space strict local minimality and attraction of a whole neighborhood of each endpoint therefore fail, even though the full-dimensional positive-probability basin events used in O57 hold.
