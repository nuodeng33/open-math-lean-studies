# O57 — random representation selection in the printed ensemble

> The [subcritical extension](../MAIS-O52/EXACT-DECAY-THRESHOLD.md) and [critical and supercritical sign-only event](CRITICAL-SIGN-SELECTION.md) together cover all positive decays on S5. The latter two regimes identify both sets explicitly.

Source: [MAIS-O57, Problem 5.7](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O57.md), canonical [MAIS-A5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A5/MAIS-A5.tex). AI-assisted candidate solution, 2026-12-10. The literal statement permits empty key sets; the proof uses this fact and does not prove variability among two successful nonempty learned circuits.

## Theorem

For the ReLU width-128 S_5 ensemble, take g=120, lambda=1/(12g)=1/1440, and any tau>0. For every measurable selection of complete Clarke trajectories and Lebesgue-almost every sufficiently small epsilon>0, there exist distinct sets K,K' with strictly positive liminf late-time probabilities in the sense of O57. One set is empty and the other nonempty. The proof works for any positive width and any finite group with a nontrivial sign character, with the corresponding lambda.

## 1. Convergence and energy identity on every trajectory

The full-table objective E=CE+lambda||theta||^2 is locally Lipschitz and definable in the real exponential structure, hence admits a compatible Whitney stratification. For an absolutely continuous trajectory, its velocity is tangent to its current stratum almost everywhere, and the restriction of each Clarke subgradient to the tangent space agrees with the stratum gradient. Thus the chain rule along any complete solution theta' in -partial_C E gives (E o theta)'=-||theta'||^2 a.e. This is the path-differentiability/stratifiable chain rule, not an assumption of uniqueness at kinks.

The solution remains in a compact sublevel set. Its energy has a limit E_*. The cluster set is compact and lies on that level. The nonsmooth Kurdyka-Lojasiewicz inequality, uniformized over this compact set, gives a positive increasing desingularizing function phi on a sufficiently small positive energy gap with phi'(E-E_*) dist(0,partial_C E)>=1. Along the trajectory this implies -d phi(E-E_*)/dt >= ||theta'|| a.e. whenever the gap is positive. If the gap reaches zero in finite time, the energy identity implies that the trajectory is thereafter constant. In either case the tail has finite length and theta converges. This applies to every selected trajectory.

References for the chain rule and KL inequality:
- J. Bolte, A. Daniilidis, A. Lewis, M. Shiota, "Clarke Subgradients of Stratifiable Functions", SIAM J. Optim. 18 (2007), 556–572, https://doi.org/10.1137/060670080.
- D. Davis, D. Drusvyatskiy, S. Kakade, J. D. Lee, "Stochastic subgradient method converges on tame functions", https://arxiv.org/abs/1804.07795.

## 2. A positive-probability empty-key event

There is an open set of initializations in which all preactivations are strictly negative. The logits are identically zero and the only gradient is weight decay, so the unique trajectory is uniform exponential shrinking, remains strictly inactive at every finite time, and has K_epsilon=empty at all times. Gaussian full support yields probability q_0>0 for every tau>0. The additive strictly active basin in [O55](../MAIS-O55/PROOF.md) provides an alternative non-learning empty-key event; the dead chamber suffices for O57 as written.

## 3. A uniformly low-loss positive-probability event

Let chi be the sign character of S_5. For one neuron set u=v=w=t chi with t=1/2, all other neurons zero. One fourth of the input pairs have chi(a)=chi(b)=1. On those pairs logits are 2t^2 chi(c) and the correct answer has positive sign. All other pairs have zero logits. Thus
$$E-\log g=\tfrac14\log\cosh(2t^2)-t^2/2+3g\lambda t^2.$$
With the stated lambda and t, log cosh x<=x^2/2 gives E-log g<=-1/32. The elementary inequality follows by integrating tanh x<=x for x>=0 and evenness. By continuity there is a nonempty open ball of initial parameters with E<log g-1/64. Its Gaussian probability q_1 is positive; Section 1 keeps every trajectory starting there below that level forever.

Let F_c be the centered logit tensor, with the normalized L^2 inner product over G^3, and C=E_{a,b} F_c(a,b,ab). Jensen's inequality gives CE>=log g-C, so C>1/64 on the low-loss event. By the character formula for g times the indicator of the correct product, C=sum_{rho nontrivial} d_rho <F_c,psi_rho> (or the equivalent conjugate convention). For S_5 all characters are real. Hence at least one b_[rho] is at least C/(||F_c|| sum d_rho). All trajectories in this event have ||theta||^2<=log g/lambda. The pointwise bound |F(a,b,c)|<=||theta||^2/sqrt(2) follows from ReLU Lipschitzness and 2ab<=a^2+b^2; centering is an L^2 contraction. The sum of the nontrivial S_5 irreducible dimensions is 25. Therefore some key weight is uniformly at least sqrt(2)lambda/(1600 log g)>0. Choose epsilon below this number.

By Section 1 the parameters converge. On the low-loss event the centered limiting tensor cannot vanish, by the uniform C bound. Thus all its relative spectral weights converge. For each measurable selection, exclude the at most countable union of atoms of these limiting weights under the Gaussian law restricted to the low-loss event. For every remaining sufficiently small epsilon, the key set on this event is eventually constant and nonempty. There are only finitely many sets, so at least one nonempty set K has strictly positive probability as this eventual value on the low-loss event. Bounded convergence (or Fatou's lemma) implies liminf mu_t({K})>0. Section 2 gives liminf mu_t({empty})>=q_0>0.

This proves the precise existential statement in O57. It does not claim that both outcomes learn the full multiplication table; it does not prove full ReLU law convergence outside the low-loss event, or identify probabilities among two nonempty successful mechanisms.

The rational gap constant was checked by verify_agenda_extensions.py. The analytic argument uses classical external KL and stratification results; no end-to-end Lean or independent external verification yet.
