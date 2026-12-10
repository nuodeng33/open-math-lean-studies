# O45 — recovery at high sparsity and a literal transfer construction

Subsequent results give an [interior-sparsity transfer witness with arbitrarily overcomplete dictionaries](OVERCOMPLETE-TRANSFER.md) and an [antipodal failure region with active codes](ANTIPODAL-ACTIVE-FAILURE.md). The [earlier O46 submission](https://github.com/Math-for-AI-Safety/MAIS/issues/20) already gives one explicit high-sparsity positive instance using the solo-cap gap in §1.

Source: [MAIS-O45](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O45.md), Problem 5.5 of A4. AI-assisted candidate partial theorem, 2026-12-10. Part (2) below uses the literal dictionary-size quantifier d>=1 of A4; it does not prove a transfer theorem for an overcomplete dictionary.

## 1. Antipodal warm-up: an explicit uniform high-sparsity recovery region

Let W*=(e1,-e1,e2,-e2), q=1-S, v=q(1+3S)/12. Assume d>=4, 0<alpha<2, 0<epsilon<1/2. Set eta=min(epsilon,1/4) and
$$
\Delta=(1-\alpha/2)_+^3-(1-\alpha/[2(1-\eta)])_+^3.
$$
Then a sufficient condition for REC_S(W*;d,alpha,epsilon)=1 is
$$
\boxed{S^3\Delta>(1-S)(2S+1)^2.}
$$
In particular for every fixed alpha in (0,2), every fixed epsilon in (0,1/2), and every d>=4, all global dictionaries recover all four signed directions for sufficiently high S, with the displayed uniform bound independent of d. For S=999/1000, alpha=1, epsilon=1/4 the condition holds (Delta=19/216).

Proof. For an activation h, define G_D(h) as the improvement over the zero code:
$$
G_D(h)=\sup_{a\ge0}[2\langle h,Da\rangle-\|Da\|^2-\alpha\|a\|_1].
$$
It lies in [0,||h||^2]. Let D0 consist of the four signed axes plus zero columns. On a single-feature event h=t e, t in [0,1] and e one of the four signed axes, G_D0(h)=(t-alpha/2)_+^2. Indeed the triangle inequality ||Da||<=||a||_1 gives the same upper bound for any D; D0 attains it with the corresponding unit atom.

If a dictionary D does not eta-recover, it must be missing an atom in at least one of the four directional caps: these caps are disjoint since 2(1-eta)^2>1, so one atom per cap gives an injection. For a missing cap e, all atoms satisfy e dot D_j<=1-eta, including zero atoms. For s=e dot Da>=0, we have ||a||_1>=s/(1-eta), ||Da||>=s. For s<0 the gain is at most zero. Maximizing over s gives
$$
G_D(te)\le(t-\alpha/[2(1-\eta)])_+^2.
$$
The expected advantage of D0 on the solo event for that missing feature is at least q S^3 Delta/3 by direct uniform integration. On each other solo event D0 is no worse. The possible disadvantage on all events with two or more nonzero sampled features is at most their total second moment. For h=(X1-X2,X3-X4), this equals
$$
E\|h\|^2 1_{\mathrm{multi}}=4v-4q S^3/3=q^2(2S+1)^2/3.
$$
The stated strict inequality ensures J(D0)<J(D), excluding every nonrecovering global minimizer. Attainment follows by compactness of unit-ball-constrained dictionaries and continuity: for each h the minimization can be restricted to ||a||_1<=||h||^2/alpha<=2/alpha; then minimize a continuous function on a fixed compact set and use dominated convergence.

For alpha>=2sqrt(2), every h in [-1,1]^2 has norm at most alpha/2. For every dictionary the zero code is optimal by the same norm bound, so the zero dictionary is a global minimizer and REC=0. We do not classify the entire intermediate region or exact finite-S phase boundary.

## 2. Literal solution of the transfer existence question

Take (m,n,S,lambda)=(2,1,3/4,1), (d,alpha,epsilon)=(1,1,1/4). The input model is exactly A4, whose dictionary-size definition is d>=1. We show both minimizer sets are nonempty, all regularized minimizers recover, and every unregularized minimizer fails the injective recovery condition.

Put a=w_1^2, b=w_2^2 and v=13/192. For either output, condition on the other feature and use the independent-copy covariance identity and own-input Lipschitz constant a or b. Expansion about the mean yields L_1>=v(1-2a), L_2>=v(1-2b) as in O51, and both losses are nonnegative. The pure solution stores one feature exactly and predicts the other at its mean, achieving objective v. If any mixed solution had objective<=v, the covariance bounds imply a+b>=1/2 and max(a,b)>=1/4. Writing M=max(a,b), l=min(a,b)>0, its objective is at least
$$v+2l(\lambda M-v)>v$$
because lambda=1 and 1/4>v. Contradiction. Every regularized minimizer is thus pure, with the one nonzero weight equal to +1 or -1 (zero reconstruction error on a continuous interval forces own slope 1), and exactly one stored feature.

For the unregularized problem the pair W=(1,-1), biases zero, achieves q^2/3=1/48<v. Any solution dropping a feature pays at least v. Therefore every minimizing solution, if attained, has two nonzero columns. Attainment needs proof because W,b are unbounded. Choose a minimizing sequence with losses eventually <=1/32, less than qS/3=1/16. On the event only feature i is sampled continuously, its own output is ReLU(A_i X_i+b_i) with A_i=w_i^2. If A_i tends to infinity along a subsequence with bounded loss, then for each fixed eta>0, eventually A_i(1-eta)+b_i<=0: otherwise on [1-eta/2,1] the prediction is at least A_i eta/2 and the loss diverges. It follows that the conditional loss is asymptotically at least integral_0^1 x^2 dx=1/3, contradicting the strict total-loss bound since the solo event has probability qS. Both weights are bounded. The all-zero event bounds each positive bias. Each negative bias can be clamped below at -sum_j max(w_i w_j,0), without changing any outputs on [0,1]^2. Hence a bounded minimizing sequence exists, and continuity yields a global minimizer.

For a regularized minimizer, scalar activation is h=s X with s=+1 or -1. The single dictionary atom D belongs to [-1,1]. The matching unit atom s yields improvement (X-1/2)_+^2, strictly positive in expectation. A wrong-sign or zero atom cannot improve; a matching-sign atom of magnitude c<1 has effective l1 penalty 1/c on the represented amplitude, hence strictly smaller expected improvement than c=1 (a positive-measure interval X>1/2). Thus every dictionary optimum is exactly s, recovering the one nonzero feature direction. For every unregularized minimizer there are two nonzero features and d=1, so no injective map to the dictionary exists; REC=0 (the dictionary optimum exists by compactness as above).

This gives a witness for the existence question (part 2) using an interpreter that can store one atom. The [overcomplete transfer proof](OVERCOMPLETE-TRANSFER.md) gives another witness with room for both source features. The full classification in part (1) remains open. Exact constants for the witness in this section and the recovery inequality were checked locally in verify_stage3.py.
