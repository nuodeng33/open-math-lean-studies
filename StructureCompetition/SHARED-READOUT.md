# Adaptive versus shared readouts, at the dimension of the target

Let $W$ be an $n$-dimensional subspace of a finite-dimensional
Euclidean space. The targets are the unit sphere $S(W)$. Each
available computation supplies a linear space $S$ of outputs by
free final readout. The family $\mathcal S$ is prescribed by
the computation model. For $k\ge1$ put
$$
 w_k=\inf_{S_1,\ldots,S_k\in\mathcal S}\,
          \sup_{x\in S(W)}\min_i\operatorname{dist}(x,S_i),\quad
 w_*=\sup_{x\in S(W)}\inf_{S\in\mathcal S}\operatorname{dist}(x,S).
$$
A finite list is selected before the input is known. The individual
linear coefficients can always depend on the input. This is a
restricted version of the classical finite-library width, as in
[Temlyakov, §9](https://www.math.ucdavis.edu/~saito/data/hadc/temlyakov-nonlin.pdf#page=63).
Here even the available subspaces of dimension $n$ can fail to
supply $W$. Unrestricted subspaces of that dimension give zero
already at $k=1$. We take the compact closure of each dimension
of $\mathcal S$ in its Grassmannian when using minima. The values
do not change since projector distance bounds the change of the
loss uniformly.

## 1. A two-dimensional quotient

Suppose $w_1=\delta>0$ and there is a space $V\subset W$ of
codimension two such that, for each $x\in W$, some $S\in\mathcal S$
contains $V+\mathbb R x$. Then
$$
     w_*=0,\qquad
     \delta\sin\frac{\pi}{2k}\le w_k\le\sin\frac{\pi}{2k}.          \tag{1}
$$

For the upper bound use $k$ equally spaced directions on the
projective circle of $L=W\ominus V$ and one subspace containing
each together with $V$. For the lower bound let
$\sigma_i=\|(I-P_{S_i})|_W\|\ge\delta$ and use a unit right
singular vector $v_i$ for the largest singular value. Any point
approximated with error at most $\eta$ by this subspace satisfies
$|\langle x,v_i\rangle|\le\eta/\sigma_i$. For $\eta<\delta$ the
covering by these zones implies
$$
             \sum_i 2\arcsin(\eta/\sigma_i)\ge\pi
$$
by the [zone theorem of Jiang and Polyanskii](https://arxiv.org/pdf/1703.10550#page=2).
In dimension two this follows simply by lengths. This proves (1)
for all $k$, also when $\eta\ge\delta$. The lower bound is a direct
application of that theorem and needs no common prefix of the
competitors. The upper bound alone uses the marked subfamily.

## 2. Leading constant for a prescribed common space

Now impose $V\subset S$ on the family, with the same two assumptions,
and write $w_k^V$ for its value. Choose an orthonormal frame of $L$
and let $u(t)=(\cos t,\sin t)$ in that frame, modulo direction
$t\equiv t+\pi$. With closure taken **after** imposing the restriction,
put
$$
  \sigma(S)=\|(I-P_S)|_L\|,\qquad
  a(t)=\min_{S\ni u(t)}\sigma(S).
$$
On this incidence $\sigma(S)=\operatorname{dist}(u'(t),S)$.
Assume the family semialgebraic, so that $a$ is semialgebraic
on the projective circle and continuous except possibly at
finitely many points.

**Limit and distribution.**
$$
             \lim_{k\to\infty} k w_k^V
                           =\frac12\int_0^\pi a(t)\,dt .           \tag{2}
$$
For any asymptotically optimal lists, the angles closest to the
selected subspaces become distributed according to
$a(t)\,dt/\int_0^\pi a$. This means weak convergence of the
empirical probability measures, including repeated choices.
The density is defined by actual spaces and their specified limits.
It is independent of basis choices in the computational registers.
Changing the orthonormal frame just transports the angular measure.

**Proof.** Project away $V$. A test on the unit circle of $L$
is necessary and also sufficient by linear homogeneity and
orthogonality. For one subspace the squared error on this circle
is
$$
        m^2\cos^2(t-t_0)+\sigma^2\sin^2(t-t_0)
$$
with $m\le\sigma$ the smaller singular value and $t_0$ its angle.
For $0<\eta<\delta$ the part within tolerance $\eta$ is empty or
a single closed interval on the projective circle. Its length
is at most $2\arcsin(\eta/\sigma)$. Conversely if $m=0$ this
length is attained.

Let $a_\eta(t)$ be the minimum of $\sigma(S)$ over subspaces
approximating $u(t)$ within $\eta$. As $\eta\downarrow0$ these
functions increase to $a(t)$ by compactness. On any interval
covered by a single subspace at tolerance $\eta$ one therefore has
$$
             \int_{\rm interval} a_\eta(t)\,dt
                    \le 2\sigma\arcsin(\eta/\sigma)
                    \le 2\eta(1+O(\eta^2/\delta^2)).
$$
Sum and use bounded convergence on the circle to get the lower
bound in (2). The upper bound in (1) is valid with the restriction
and ensures that the relevant tolerances tend to zero.

For the matching bound, use a finite upper step approximation to
$a$ with integral arbitrarily close to the desired integral. This
exists by piecewise continuity. In each step of length $l$ and
height $b$ use at most $\lceil lb/(2\eta)\rceil$ equal intervals
with the minimizing exact subspace at the midpoint of each.
The error is bounded by $b|\sin(t-t_0)|\le\eta$ there. A minimizing
limit subspace can be approximated with arbitrarily small additional
error. Taking $\eta$ a fixed factor above half the step integral
divided by $k$, then letting the factor decrease to one and refining
the approximation, proves (2).

For any open arc $J$, take a closed subarc of its interior.
Every interval meeting the subarc has its center in $J$ once
$\eta$ is small, since all radii are $O(\eta/\delta)$. Apply
the preceding integral lower bound on that subarc, divide by $k$
and use optimality in (2). Exhausting $J$ gives the desired lower
limit for the fraction of centers there. Apply the result to the
complementary open arc as well. Boundary angles have zero limiting
mass. This proves the distribution assertion. Unused subspaces or
arbitrarily chosen minimizing angles when the two singular values
agree do not affect it.

## 3. Polynomial evaluation without strategy labels

Let $X=\Pi_{64}$ in the ordinary coefficient norm. Use **all**
six-product programs starting with $1,X_{\rm var}$, with unrestricted
real linear combinations at each gate, and all final linear readouts.
Here $X_{\rm var}$ denotes the polynomial variable. Each strategy
is determined by its actual linear readout space, irrespective of
how it was obtained. Thus invertible changes of register basis,
exchange of factors, removal of redundant gates and reordering
preserving the space cannot affect these statements.

For every real monic centered target of degree 44,
[PENCIL-SELECTION](../MultiplicationBudget/general-degree/PENCIL-SELECTION.md)
constructs an eight-dimensional $W$ from a weak factorization of that
target. Its four-product space $V$ has dimension six. Here:

* All elements of $W$ are individually obtainable over the same $V$.
  The additional two products may both be taken to be products of
  monic twelves at distinct positions, after the target is chosen.
* [The shared-space obstruction](../MultiplicationBudget/general-degree/ONE-DIRECTION-SHARED.md)
  proves $\delta>0$ even over the unrestricted six-product family,
  including its limits. This needs a real restriction on the
  available spaces, since six products allow eight independent
  registers, matching $\dim W$.
* Hence the unrestricted value has the strict penalty (1) for
  **every finite** $k$. Any fixed norm gives the same positivity
  and order $1/k$ by norm equivalence and homogeneity. The exact
  constants in (1) and (2) use the Euclidean metric.
* For lists retaining $V$, (2) applies both to the family actually
  starting with that prefix and to the larger family whose final
  readouts contain it. Each is semialgebraic by real projection of
  the finite coefficient descriptions, after fixing the ranks.
  One additional product makes $w_1=0$ by the same construction.
  These facts concern the cost of supplying the selected whole
  space $W$. They do not determine the minimum cost of the given
  degree-44 polynomial.

The distinction here is the time at which one fixes the entire
readout space. Even one degree history suffices for the adaptive
upper bound. The example proves no strict inequality between A, B
and C as history labels, nor between representations in a model
which already allows the readout space itself to vary after seeing
the input.

## 4. Strictness at every budget

[An explicit nested sequence](../MultiplicationBudget/general-degree/THREE-SHARED.md#5-a-nested-example-for-every-budget-with-exact-individual-outputs)
gives one target space of dimension $m+2$ for **each** $m\ge6$.
Every member is exactly attainable with $m$ products. For a fixed
readout space even closure requires $m+1$ products. Thus $w_*=0$
and $w_k>0$ at each finite $k$ for the $m$-product model.
At $m=6$ use (1) as well. The spanning condition in §1 has not
been assumed for the subsequent members of the sequence.
