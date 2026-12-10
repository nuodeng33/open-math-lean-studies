# O44 — existence for every positive penalty and an exact orthogonal-storage tail

**Current result:** [O44(1) strict all-minimizers separation](STRICT-SEPARATION.md) now supplies the explicit comparison that the earlier sections below leave open. See [independent review](STRICT-REVIEW.md) and [Lean scope](../Formal/COHERENCE.md). The five-feature map remains open.

The [endpoint analysis and prior-work audit](REGULARIZATION-ENDPOINTS.md) give the stronger previously submitted tail $\lambda>v$, the limit as $\lambda\downarrow0$, and an explicit bracket for the onset of exact pure storage.

AI-assisted candidate proofs, 2026-12-10. Source: [MAIS-O44](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O44.md), [A4](https://github.com/Math-for-AI-Safety/MAIS/tree/main/agendas/A4). The loss is the tied ReLU reconstruction loss, the penalty is R=sum_{i!=j}<W_i,W_j>^2 (ordered pairs), m>n>=1, S in (0,1), q=1-S, mu=q/2 and v=q(1+3S)/12. Write E_lambda=L+lambda R and B=(m-n)v. These results give genuine portions of O44 and O50, not the full O44 intermediate-regime problem.

## 1. No escape of minimizing sequences when lambda>0

The global infimum E_* is finite (orthogonal storage gives B). More strongly, every sequence of bounded objective for which W is unbounded satisfies
$$\liminf E_\lambda\ge E_*+q/3$$
along a subsequence with unbounded norms and convergent objective; in particular no such subsequence can occur in a minimizing sequence.

Proof. Extract a subsequence with objective tending to a finite limit e, each column norm either bounded or tending to infinity, and at least one diverging column. Since lambda>0, R is uniformly bounded. Thus every off-diagonal Gram entry is bounded; pass to a subsequence on which they all converge. Every bounded column converges after extraction. Normalize the diverging columns and extract limiting unit directions. Bounded off-diagonal Gram entries imply these unit directions are mutually orthogonal and orthogonal to every limiting bounded column.

The all-zero input atom of probability S^m bounds the positive part of each bias. For bounded columns, all entries of the corresponding Gram row are bounded. Clamp their biases from below at minus the sum of positive entries of that row, without changing any output on the input cube. The resulting biases of bounded columns have a convergent subsequence.

For a diverging column i, the corresponding preactivation is a_i X_i+b_i+Z_i, a_i=||W_i||^2 tending to infinity, with |Z_i|<=K uniformly because all off-diagonal entries are bounded. For each fixed epsilon in (0,1), eventually a_i(1-epsilon)+b_i+K<0: otherwise on X_i>=1-epsilon/2 the output is at least a_i epsilon/2-2K and the bounded-loss hypothesis fails on a fixed positive-probability interval. Hence that output is zero whenever X_i<=1-epsilon, and liminf L_i>=q(1-epsilon)^3/3. Let epsilon tend to zero. Each diverging column costs at least q/3.

Now replace all diverging columns by their limiting unit directions and set their own biases to zero. These columns reconstruct their features exactly, and their cross terms with all others vanish. Keep the limiting bounded columns. For each bounded output separately, the original limiting loss is the average, over the independent inputs corresponding to the diverging columns, of the loss with a constant bias offset. Choose the offset minimizing that conditional expected loss on the compact cube of those inputs. This cannot increase that output loss. (The limit follows from continuity and bounded Gram coefficients and clamped bias.) All penalties involving a diverging column have been removed, while the remaining Gram entries are the limits of the old ones. Therefore this finite replacement has objective at most e-r q/3, where r>=1 is the number of diverging columns. Thus e>=E_*+q/3.

Consequences: every sublevel strictly below E_*+q/3 has uniformly bounded W. A minimizing sequence has bounded W; clamp negative biases as above and use the all-zero atom to bound positive biases. Compactness and continuity give attainment for every lambda>0, for all m,n,S in the stated range. There is no assertion that the unregularized problem always attains its infimum.

## 2. A uniform finite penalty sufficient for all minimizers to be exactly orthogonal

For every i write a_i=||W_i||^2. Conditional on other inputs, the ith reconstruction as a function of X_i has Lipschitz constant a_i. For an independent copy X_i', the conditional covariance identity and independence give Cov(X_i,f_i(X))<=a_i v. Expanding the squared error about mu and dropping a nonnegative square proves L_i>=v(1-2a_i). Also L_i>=0.

Put k=m-n+1 and a=1/(2k). Any network with E_lambda<=B must have at least n columns with a_i>=a. Otherwise at least k columns have a_i<a, so their combined losses alone exceed k v(1-2a)=B.

Select n such columns and let A be their Gram matrix. Since R<=B/lambda, the operator norm of A-diag(A) is at most sqrt(B/lambda). If
$$\lambda\ge T=4B/a^2=16(m-n)(m-n+1)^2v,$$
then A has all eigenvalues at least a/2. The selected n columns span R^n; their frame matrix has the same eigenvalues as A. For every remaining column W_j, the ordered cross terms between it and the selected columns contribute at least a||W_j||^2 to R. Thus
$$E_\lambda\ge B+(\lambda a-2v)\sum_{j\ {\rm outside}}\|W_j\|^2.$$
At lambda>=T the coefficient is strictly positive. Every network with E_lambda<=B consequently has all outside columns zero. It then has L>=B, so E_lambda<=B forces E_lambda=B and R=0. The n stored outputs must reconstruct exactly, which on the positive-measure continuous solo input event forces each selected squared norm to be 1 and its bias zero. Each dropped feature has mean bias mu. Conversely, such orthonormal storage attains B. These are exactly all global minimizers (up to choosing the stored features and the orthonormal frame).

For the specific O44(2) tuple m=5,n=2,S=999/1000 the threshold T is 3997/15625=0.255808. For every lambda>=T the complete set of minimizing coherences is the singleton {0}. This does not characterize the intermediate lambda region, and this large-penalty tail does not meet O44(1)'s strict task-loss requirement.

## 3. A nonempty small-penalty region, with guaranteed attainment

For m>n>=2, the simplex construction of [O4](../MAIS-O4/SIMPLEX-JUMPS.md) has objective at most
$$B-v+B_n(q)+\lambda(n+1)/n,$$
where B_n(q)=(n+1)q^2/(3n)+(n+1)(n-1)q^3/(4n). If B_n(q)<v and
$$0<\lambda<\frac{n}{n+1}(v-B_n(q)),$$
every regularized global minimizer exists by Section 1 and has L<=E_lambda<B. The exact plateau of O4 implies its coherence is at least 1/n. The bound supplies the strict task-loss portion of O44(1) in a nonempty interval, but does not establish a strict decrease relative to all unregularized minima.

## 4. Consequence for training dynamics (O50)

On any complete Clarke gradient flow with lambda>0 and initial E_lambda<E_*+q/3, the energy identity follows from the stratifiable chain rule (the loss is semialgebraic by the O4 proof). Section 1 bounds W for the whole path. The all-zero atom bounds every positive bias. If a negative bias lies strictly below minus a uniform bound on the sum of positive Gram entries, its output is identically zero in a neighborhood and all Clarke subgradients in that bias coordinate vanish. Absolute continuity therefore prevents any bias from escaping to minus infinity. The trajectory is bounded. The nonsmooth Kurdyka-Lojasiewicz finite-length argument (cf. O57) gives convergence to a Clarke critical point, not necessarily a global minimizer.

For m=n+1 this convergence event has positive Gaussian probability with the O50 initialization b=0: the orthonormal storage matrix at b=0 has energy q/3, and E_*>0 (attainment plus L=R=0 would contradict the positive cost of dropping at least one feature). Continuity gives an open neighborhood of such initial W below E_*+q/3; Gaussian full support gives positive probability. No assertion about the full outcome probabilities, monotonicity in lambda or general unregularized trajectories.

Arithmetic constants: verify_stage4.py. The analytic compactness and nonsmooth flow proofs require independent audit and are not end-to-end Lean.
