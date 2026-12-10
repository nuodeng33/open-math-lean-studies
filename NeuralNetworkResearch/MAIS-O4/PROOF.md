# O4 — semialgebraic performance frontiers and a strict coherence jump

The [subsequent audit and proof](ATTAINMENT-AND-PLANAR-JUMPS.md) establish attainment, right continuity, and three explicit jumps for five planar features. They also spell out the identically-zero slicing case in §1 below. The [affine simplex comparison](SIMPLEX-JUMPS.md) establishes the first packing jump at every sparsity and bounds the general critical cap.

Source: [MAIS-O4, Problem 5.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md), [MAIS-A4](https://github.com/Math-for-AI-Safety/MAIS/tree/main/agendas/A4). AI-assisted candidate partial theorem, 2026-12-10. No external acceptance, priority claim, or Lean verification.

Write q=1-S and v=q(1+3S)/12, as in the original problem. For the tied ReLU toy model, let P(c) be the infimum of the expected reconstruction loss subject to the coherence cap c.

## 1. General semialgebraicity

For fixed positive integers m,n, the graph of P is semialgebraic jointly in (S,c) on 0<S<1, 0<=c<=1. In particular, for fixed S it is piecewise real analytic on finitely many open intervals, with one-sided algebraic (Puiseux) expansions at the endpoints. This does not establish the stronger requested analytic extension across every closed interval endpoint; fractional powers may obstruct it.

Proof: expand the mixture distribution into its finitely many supports J. The term for a support is S^(m-|J|)q^|J| times the integral over [0,1]^J of the squared error. For each output split the integral across the sign of its affine preactivation, which has polynomial coefficients in W,b. On each of the two resulting polytopes the integrand is a polynomial in input and parameters. For J empty this is simply evaluation. For positive dimension, every vertex is obtained from a subset of the finitely many bounding hyperplanes by Cramer's rule, on the chart where the relevant determinant is nonzero. Feasibility, equalities of vertices and all required orientation tests are semialgebraic after clearing denominators with their known signs. One can partition into finitely many such sign charts and use a pulling triangulation of each full-dimensional polytope, with fixed vertex ordering. Incidence and triangulation choices are finite; lower-dimensional polytopes have zero full-dimensional volume. Integration of a polynomial over a simplex by its affine parametrization produces rational functions of the vertex coordinates and polynomial integrand coefficients, with the absolute determinant factor. Thus each support integral is piecewise rational and semialgebraic, including degenerate parameter strata. The full loss is semialgebraic.

The coherence constraint is equivalently (W_i dot W_j)^2 <= c^2 ||W_i||^2 ||W_j||^2 for all i!=j; zero columns cause no problem. The graph of the finite infimum is described by the lower-bound property and approximation by feasible values within every positive eta. Quantifier elimination over the reals gives semialgebraicity; attainment of the infimum is not needed. Standard one-dimensional semialgebraic cell decomposition and algebraic Puiseux theory give the stated regularity.

## 2. Exact plateau and discontinuity for n=2

For every m>=3 and every S in (0,1),
$$P_{m,2,S}(c)=(m-2)v \qquad (0\le c<1/2).$$

Indeed, if there are r>=3 nonzero columns, the normalized columns in R^2 obey the Welch bound mu>=sqrt((r-2)/(2(r-1)))>=1/2. Hence at most two features are stored when c<1/2. Each dropped feature contributes at least v, and two orthogonal unit columns with mean biases for all dropped features attain this lower bound.

At c=1/2, store three features along unit vectors at angles 0, 2pi/3 and 4pi/3, with zero biases, and drop the remaining m-3 features at their mean. Then every pair of the three stored directions has inner product -1/2. For the stored outputs the squared error is bounded by 1_{X_i>0}(X_j+X_k)^2/4, since reconstruction is (X_i-(X_j+X_k)/2)_+. The inputs are independent, E X=q/2 and E X^2=q/3. Thus
$$P_{m,2,S}(1/2)\le (m-3)v+q^2/2+3q^3/8.$$
At S=3/4, q=1/4, the last two terms sum to 19/512 whereas v=13/192. In particular
$$P_{m,2,3/4}(1/2)\le (m-2)v-47/1536.$$
This is a strict downward jump of at least 47/1536, both for m=3 and m=5 and in fact every m>=3. The original continuity subquestion therefore has a negative answer. It also follows that c*>=1/2 at S=3/4. The precise value at and beyond the threshold and the endpoint-analytic-extension assertion in O4(2) remain open.

The constants are checked by verify_agenda_extensions.py. The argument uses ordinary real algebraic geometry and the Welch bound, not an end-to-end Lean development.
