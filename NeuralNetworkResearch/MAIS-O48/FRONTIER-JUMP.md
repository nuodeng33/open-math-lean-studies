# A discontinuity at perfect alignment

Let q=1−S and μ=q/2. Denote the fully aligned optimum by B=(m−k)v. All statements use the unconstrained decoder weights in Problem 5.8.

**Theorem.** For 2≤k<m and every 0<S<1 the right limit satisfies
$$
P'(0+)\le B-\min(k-1,m-k)\,q S^4/6 < B=P'(0).
$$
For k=1 and any m≥2 the right limit also satisfies
$$
P'(0+)\le (m-2)v+\min\{v,q^2/3\}.
$$
In particular the jump is strict for k=1 when S>3/7. The exact right limit and the low-sparsity one-neuron jump question remain open here.

**Proof for k≥2.** Write r=min(k−1,m−k). Choose one anchor feature X, r disjoint feature pairs (Y_j,Z_j), and k−1−r further features. Read the anchor exactly. For each pair use the row whose hidden preactivation is
$$
H_j=X+e(Y_j-Z_j)+e.
$$
This lies in [0,1+2e], so the hidden ReLU preserves it. For 0<e<1 its alignment equals 1/(1+2e²). The remaining k−1−r rows store their respective features exactly. The decoder obtains D_j=(H_j−X−e)/e=Y_j−Z_j before the output rectification. Set the pair's output preactivations to μ+D_j/2 and μ−D_j/2. These are the affine projection onto the line with direction (1,−1) through (μ,μ). Independence and equal variances give total affine squared error v per pair. On the event Y_j=0, Z_j>q, rectification saves (Z_j−q)²/4 in the first output. Its expectation is Sq times the integral from q to 1 of (z−q)²/4, namely qS⁴/12. The symmetric event gives the same gain on the other output. Other clipping can only improve accuracy. Each of the m−k−r remaining features is predicted at μ. Therefore the stated bound holds for every δ>0 by taking e arbitrarily small. Monotonicity gives the right limit. In this parameterization the decoder has coefficients of order 1/e. Positive ReLU homogeneity can instead move the scale into the encoder weights and biases without changing alignment. Bounds on both layers require a separate analysis.

**Proof for k=1.** Use one everywhere nonnegative hidden preactivation H=X−eY+e, with alignment 1/(1+e²). Choose outputs (H−e)₊=(X−eY)₊ and (1−H/e)₊=(Y−X/e)₊. The former converges uniformly to X. The latter equals Y on X=0 and converges to zero for every X>0. All these outputs lie in [0,1]. Bounded convergence gives a limiting pair loss P(X>0)E[Y²]=q²/3, with (m−2)v for the remaining features. The baseline B is also feasible at each δ. Algebra gives q²/3<v exactly at S>3/7.

## Two full-rank, functionally distinct local minima

Set (m,k)=(3,2). The first encoder has hidden activations (1+x₁,1+x₂) and decoder outputs (x₁,x₂,0), with a fixed preactivation −1 on the third channel. Its alignment is 1. The second has activations (1+x₂+x₃,1+x₃), with decoder preactivations (−1,h₁−h₂,h₂−1); its outputs are (0,x₂,x₃) and its alignment is 1/2. The first decoder preactivations are (h₁−1,h₂−1,−1). Both encoders and decoders have rank two, and removing either hidden coordinate destroys rank-two reconstruction on the interior. The maps differ in expected squared norm by 2q/3. At either parameter point, compactness of the input cube and continuity give an open neighborhood keeping the one negatively biased output off everywhere. Its loss alone is q/3, attained by the center since the other two outputs are exact. Thus their identical losses certify literal local minimality for every 0<S<1. The minima have flat parameter directions and one inactive output each.

## Source and audit

The aligned baseline follows from the conditional variance of the unseen coordinates. In the projector argument in [the original proof](PROOF.md), the vector a is a column in the projector and its transpose is the encoder row. Both the active-hidden and dead-hidden comparisons in that proof meet the printed non-strict definition. The construction above additionally separates the two functions and uses all hidden dimensions. Whether a monosemantic and polysemantic pair exists under a requirement that every output gate open on a positive-mass event remains open in this analysis.

Pinned statement and literature checked on 2026-12-10. [A4 Problem 5.8](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L438-L452) · [O48 registry](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O48.md) · [Jermyn et al.](https://arxiv.org/abs/2211.09169) use a different architecture · [Mencattini et al., v2](https://arxiv.org/abs/2605.14694v2) treat a sparse autoencoder rate–distortion setting. The contribution is tracked in [MAIS #58](https://github.com/Math-for-AI-Safety/MAIS/issues/58). This is an AI-assisted mathematical derivation pending human review.
