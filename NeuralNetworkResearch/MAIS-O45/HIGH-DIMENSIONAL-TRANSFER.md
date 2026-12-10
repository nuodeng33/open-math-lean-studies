# Recovery transfer with two retained dimensions and three interpreter slots

For [O45, part (2)](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O45.md), set
\[
(m,n,d,\lambda,\alpha)=(3,2,3,1,5/2),\qquad S=1-q.
\]
There is a fixed \(\varepsilon\in(0,1-1/\sqrt2)\) such that for every sufficiently small \(q>0\), both training minima are attained. Every regularized minimizer retains two orthonormal unit directions and every optimal dictionary recovers them. Every unregularized minimizer has three nonzero columns, spans the plane, and **every** optimal dictionary fails to recover it. The interpreter width equals the original number of features and strictly exceeds the hidden dimension. The proof defines a fixed tolerance using the uniform-square coding problem; it does not evaluate a numerical tolerance or the endpoint of the interval of \(q\).

## 1. All unregularized minimizers converge to one geometric configuration

Let \(W_{\rm ref}=(e_1,-e_1,e_2)\), with zero biases. Its loss is \(q^2/3\) because each member of the antipodal pair incurs squared error \(\min(X_1,X_2)^2\), with conditional mean \(1/6\) when both features fire. The third output is exact. For all sufficiently small \(q\), every network of loss at most \(q^2/3\) has
\[
|\|W_i\|^2-1|\le16\sqrt q,\qquad |b_i|\le20\sqrt q,\qquad
(\langle W_i,W_j\rangle)_+\le44\sqrt q\quad (i\ne j).
\]
These are the singleton estimates in the [O44 strict-separation proof](../MAIS-O44/STRICT-SEPARATION.md). Briefly, after dividing the total loss by the probability \(q(1-q)^2\) of a specified singleton, each row's conditional squared error is less than \(q\). The own-coordinate prediction approximates \(x\) within \(3\sqrt q\) at one point in each of \([1/4,3/8]\) and \([3/4,7/8]\). Both preactivations there are positive. Subtraction controls the slope and then the intercept. On a different feature's singleton the prediction is at least \((\langle W_i,W_j\rangle/2-20\sqrt q)_+\) for \(x\ge1/2\) when the inner product is nonnegative, giving the last inequality. The loss sublevel is nonempty, closed and bounded in \((W,b)\), so a minimum is attained.

Given any sequence \(q\downarrow0\) and minimizers, extract a subsequence converging to a triple of unit vectors with pairwise nonpositive inner products, and zero biases. Let the successive angular gaps of this cyclically ordered triple be \(g_i\). They each lie in \([\pi/2,\pi]\) and sum to \(2\pi\). Indeed, pairwise nonpositive inner products exclude gaps below \(\pi/2\), and a gap exceeding \(\pi\) would leave less than \(\pi\) for the other two. The numbers \(A_i=\pi-g_i\) lie in \([0,\pi/2]\) and sum to \(\pi\). Set \(a,b,c\) equal to their cosines, the three absolute inner products.

On a specified active pair of features with limiting inner product \(-k\), each active row incurs limiting conditional mean squared error
\[
\int_0^1\int_0^1\min(x,ky)^2\,dx\,dy=k^2/3-k^3/6.
\]
This limit uses boundedness, continuity of ReLU and the compact cube. Dropping all other events and rows gives
\[
\liminf L/q^2\ \ge\ \tfrac13\sum_{k\in\{a,b,c\}}(2k^2-k^3),
\]
where the sum counts all three pairs with multiplicity. The triangle-angle identity \(a^2+b^2+c^2+2abc=1\) follows by expanding \(\cos(A+B)=-\cos C\). Also \(2bc=\cos(B+C)+\cos(B-C)\le1-a\), and cyclically. Consequently
\[
\sum (2k^2-k^3)-1
=\sum k^2(1-k)-2abc
\ge 2abc(a+b+c-1).
\]
If \(abc>0\), all the triangle angles are positive and \(a+b+c>1\): for instance \(\cos A+\cos B=2\cos((A+B)/2)\cos((A-B)/2)>1+\cos(A+B)=1-c\). If \(abc=0\), the middle expression is a sum of nonnegative terms and vanishes only when every \(k\) is zero or one. The identity then requires \((a,b,c)\) to be \((1,0,0)\) up to permutation. Comparing with \(W_{\rm ref}\) forces equality. Thus every limit triple consists of an antipodal unit pair and an orthogonal unit singleton, up to feature permutation and a common orthogonal change of coordinates. In particular all finite-\(q\) minimizing triples have three nonzero columns and rank two for all sufficiently small \(q\), uniformly over the minimizer set. Otherwise a contradicting sequence would have a rank-deficient or zero-column limit of the same type.

## 2. A tolerance shared by all regularized solutions

For \(\lambda=1\) and \(64v\le1\), where \(v=q/3-q^2/4\), the [strong-penalty theorem](../MAIS-O44/PROOF.md) gives exactly the orthonormal two-column storage solutions with a third zero column. They attain the regularized optimum. By rotation and permutation fix the two retained directions to \(e_1,e_2\).

Use \(\tau=\alpha/2=5/4\) and the pointwise coding gain \(G_D(h)\) of [the planar recovery proof](PLANAR-RECOVERY.md). No singleton activation can exceed \(\tau\). After division by \(q^2\), the population gain is exactly
\[
F_Q(D)=\int_{[0,1]^2}G_D(h)\,dh
\]
for every \(q>0\); the dropped input has no effect. The three-atom maximizers of \(F_Q\) have unit, distinct indispensable atoms, all in the positive quadrant. Their extreme angles strictly straddle \(\pi/4\). Here is why the cited planar argument applies to this law. The strict improvement by adding an input-aligned unit atom uses only the positive interior density of the square. Quadrant separation uses only \(\tau\ge1\) and support in the square. The uniform-square singleton gain in the notation of §2 of that proof is \((p-\tau)_+^4/(12k)\) for \(k>0\), zero on the coordinate directions, and is strictly maximized by the diagonal. The extreme-ray rotation argument and its strictness in §§3–4 use this singleton maximum and positive density on the co-used patch. All these conditions hold for \(F_Q\).

Let \(r_*\) be the maximum, over the compact optimum set of \(F_Q\), of
\[
\max_{e\in\{e_1,e_2\}}\min_{1\le j\le3}\arccos(e\cdot D_j).
\]
All optimal atoms are unit and the function is continuous. Strict straddling gives \(r_*<\pi/4\). Fix once and for all
\[
\beta=(r_*+\pi/4)/2,\qquad \varepsilon=1-\cos\beta .
\]
The two angular caps are disjoint and both are hit by every maximizing triple. This proves injective recovery for every regularized minimizer, independently of \(q\) in the strong-penalty range.

## 3. Uniform failure for the unregularized solutions

Suppose there were arbitrarily small \(q>0\) with an unregularized minimizer recovered by some globally optimal dictionary. Pass to such a sequence with \(W\) converging, use a single permutation and orthogonal change on the limiting triple to arrange \(W\to(e_1,-e_1,e_2)\), and pass to a further subsequence of the dictionaries converging to \(D_\infty\). Compactness gives the latter subsequence. The gain \(G_D(h)\) is jointly continuous on every bounded input set: comparison with the zero code uniformly bounds optimal codes, so it is a maximum of a continuous function over a fixed compact code set.

All source norms are eventually below \(5/4\); the empty and singleton events contribute exactly zero. After dividing the gain objective by \(q^2\), a specified pair event has weight \(1-q\) and the triple event weight \(q\). The triple-event integral is uniformly bounded. For a pair \(i,j\), the conditional activation \(sW_i+tW_j\) converges uniformly on the unit square in \(s,t\) to its counterpart for the limiting triple. Uniform continuity on the compact joint domain gives **uniform convergence over dictionaries** of the rescaled population gain to
\[
F_Q(D)+F_{Q'}(D),\qquad Q'=[-1,0]\times[0,1],
\quad F_{Q'}(D)=\int_{Q'}G_D(h)\,dh .
\]
The antipodal pair contributes zero in this limit since its activation norm is at most one. The other two pairs give the two uniform squares. Hence \(D_\infty\) maximizes this two-square objective.

Each such maximizer uses three distinct indispensable unit atoms, all in the two occupied quadrants, by the same improvement and quadrant arguments from §2. Each quadrant contains at least one atom. If all three were in just one, delete a nondiagonal atom there; its expected marginal cost is at most its singleton gain, strictly less than the uniform-square diagonal gain. A diagonal in the empty quadrant gives exactly that larger gain. The two quadrant occupancies are thus \(2,1\). The isolated atom is exactly the diagonal of its quadrant since this is its unique single-atom optimum. The horizontal signed axis adjacent to that singleton quadrant has angular distance \(\pi/4\) to its diagonal and at least \(\pi/2\) to every other atom. Thus \(D_\infty\) fails at our fixed \(\beta<\pi/4\).

All three columns of \(D_\infty\) and of the limiting training matrix have unit length. With finitely many injections, one can pass to a subsequence using the same matching. Its normalized inner-product inequalities persist in the limit, contradicting the missing horizontal axis. This rules out every recovered optimizer pair for all sufficiently small \(q>0\). At finite \(q\), dictionary optima exist for each trained matrix by the same code bound and compact dictionary domain. This argument needs neither uniqueness at finite sparsity nor a formal or numerical classification of the unregularized minimizers there.
