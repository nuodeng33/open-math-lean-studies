# Arbitrary four-stage collocation nodes

**Status on 29 November 2026.** For every ordered positive node set, does there exist a positive diagonal \(D\) with \((I-D^{-1}A)^4=0\)? This work found neither a universal proof nor a counterexample. Scaling makes \(c_4=1\) harmless. The certified geometric interval in the parent directory is a separate theorem.

## Exact elimination

Write \(z_i=d_i/c_i,\ V_{ij}=c_i^{j-1}\), and \(J=\operatorname{diag}(1,2,3,4)\). Exactness on monomials gives \(A=\operatorname{diag}(c)VJ^{-1}V^{-1}\), hence \(A^{-1}D=B\operatorname{diag}(z)\) with \(B=VJV^{-1}\) and \(\det B=24\). Write \(a_S=\det B[S,S]\). The coefficient of \((-\lambda)^k\) in \(\det(I-\lambda B\operatorname{diag}(z))\) is \(\sum_{|S|=k}a_S\prod_{i\in S}z_i\). The four desired coefficients are \(4,6,4,1\).

Let \(x=z_1,\ y=z_2,\ z=z_3,\ w=z_4\), and \(t=1/(24yz)\), so \(xw=t\). The three remaining equations are linear in \(x,w\):

\[
\begin{pmatrix}
a_1&a_4\\
a_{12}y+a_{13}z&a_{24}y+a_{34}z\\
a_{123}&a_{234}
\end{pmatrix}
\binom{x}{w}=
\begin{pmatrix}
4-a_2y-a_3z\\
6-a_{23}yz-a_{14}t\\
(4-(a_{124}y+a_{134}z)t)/(yz)
\end{pmatrix}.
\]

On the chart \(\delta=a_1a_{234}-a_4a_{123}\ne0\), solve rows one and three by Cramer's rule and retain row two, \(xw=t\), and positivity. The exact rational equivalence is Lean-checked in **MatrixCertificates.FullFour.positive_system_iff**. It applies to arbitrary coefficients when \(y,z>0\). The search program clears the positive denominators and can permute indices before selecting a nonzero pivot. If every such pivot vanishes, use the original equations or select another pair of rows. Singularities of a fixed chart really occur: the first-pair pivots at \((1,2,3,4)\) and \((1,2,6,7)\) are \(-275/6\) and \(856/75\), respectively.

## Two uniform reductions

Holden gives a Cauchy representation for \(A^{-1}\). For one-based ascending indices let \(t_{ij}=c_i/(c_j-c_i)>0\) for \(i<j\). Then \(B_{ii}=i+\sum_{j<i}t_{ji}-\sum_{j>i}t_{ij}\). Thus \(z_i=1/i\) already yields determinant one and
\[
\mathrm{tr}(A^{-1}D)=4-\sum_{i<j}(1/i-1/j)t_{ij}<4 .
\]
Replace \(z_1\) by \(1/s\) and \(z_4\) by \(s/4\). For every ordered grid there is a solution \(s>1\) of the trace-four equation with determinant still one. After multiplication by \(s\) this is a quadratic with positive leading coefficient and negative value at \(s=1\). This implication is Lean-checked in **trace_and_product_of_transfers**. The middle two characteristic coefficients remain to be enforced.

A second approach starts with \(p(x)=x\prod_{j=1}^3(x+r_j)\) for \(r_j>0\). Setting \(d_i=p(c_i)/p'(c_i)\) enforces eigenvalue one. Let \(P(r)=\prod_i(r+c_i)=\sum_{k=0}^4 e_k r^{4-k}\), and \(H_j=\sum_{\ell=1}^j1/\ell,\ H_0=0\). The inverse trace can be imposed using the following scalar function:
\[
T(r)=\mathrm{tr}[(\operatorname{diag}(c)+rI)^{-1}A]
=\frac{\sum_{k=0}^4 (H_4-H_{4-k})e_k r^{4-k}}{P(r)},\qquad
\mathrm{tr}(D^{-1}A)=H_4+\sum_j T(r_j).
\]
Indeed \(X=V^{-1}\operatorname{diag}(c)V\) is the companion matrix for multiplication by \(x\) modulo \(\prod_i(x-c_i)\). Cofactor expansion gives \((rI+X)^{-1}_{\ell\ell}=\sum_{k=0}^{4-\ell}e_k r^{3-k}/P(r)\) for one-based \(\ell\). Taking the trace of \(X(rI+X)^{-1}J^{-1}\) gives the formula for \(T\). The last equality follows from \(p'/p=1/x+\sum_j1/(x+r_j)\).

The positive weights \(e_k r^{4-k}/P(r)\) sum to one. Differentiating \(T\) with respect to \(\log r\) gives minus the covariance of \(k\) with the strictly increasing sequence \(H_4-H_{4-k}\). Thus \(T\) decreases strictly from \(H_4\) to zero. Writing \(u_j=T(r_j)\), the condition \(\sum_j u_j=23/12\) enforces the inverse trace. The remaining equations on the two-dimensional weight triangle are \(\prod_i z_i=1/24\) and \(\mathrm{tr}(A^{-1}D)=4\). These suffice since determinant, the first and third elementary coefficients, and the root \(1\) fix a monic quartic to \((X-1)^4\). Existence of such a common zero for every node set remains unproved. Excluding this particular ansatz cannot disprove the full conjecture. This second route is an analytic derivation, outside the Lean theorem.

## What the searches establish

The global solver invocation submitted the quantified counterexample statement over all three real node ratios and four positive diagonal coordinates to Z3 5.4.1. It returned **unknown (timeout)** at 50 seconds. The fiber program instead uses exact rational resultants, factor fields and certified Arb intervals to classify individual rational instances. It keeps both bivariate equations and positivity, divides out only monomials in positive variables, and reports uncovered nonlinear residual gcds. Failed isolation is explicitly inconclusive.

| Nodes | Positive diagonals | Strictly decreasing \(z_i\) among them | Strictly positive eigenpolynomial coefficients, up to scale |
|---|---:|---:|---:|
| \(1,2,3,4\) | 1 | 1 | 1 |
| \(1,2,6,7\) | 2 | 1 | 1 |
| \(1,5,11,71\) | 6 | 2 | 1 |

Every finite physical solution was classified in these fibers. Uniqueness of the positive diagonal, uniqueness after requiring decreasing \(z_i\), and constancy of the total count across the domain all fail. Exactly one strictly positive eigenpolynomial was observed in eleven tested fibers including these three. This gives neither existence nor uniqueness uniformly. These counts are algebraic/Python checks, without a Lean certificate. A separate exact linear-feasibility test sought constant separating functionals on the coefficient-simplex boundary via Cauchy–Binet and positivity of generalized Vandermonde minors. None separated any three-element support under that sufficient test.

Reproduce from this directory using Python with python-flint 0.9.0 and z3-solver 5.4.1.0. The optional floating-point face probe also uses NumPy and SciPy.

    python search.py eliminate 1 2 3 4
    python fiber.py 1 2 3 4
    python fiber.py 1 2 6 7
    python fiber.py 1 5 11 71
    python search.py global --seconds 50
    python boundary.py

The separate symmetric-coordinate boundary test, **face_qe.py**, represents all sorted positive nodes by the elementary coefficients of a quartic whose Hermite matrix is positive definite. Eliminating the overall polynomial coefficient and node scales leaves five variables or fewer. The direct exact queries for supports (1,2,3), (2,3,4), and (1,4) each timed out after 65 seconds; no feasibility conclusion follows.

From MatrixFormal run **lake build MatrixCertificates.FullFourPencil**. The headline **MatrixCertificates.FullFour.nodal_pencil_iff_two_equations** identifies the determinant of the actual Vandermonde-normalized matrix pencil with the Cramer chart on every distinct node set satisfying its nonzero-pivot condition. The reduction does not prove that the two equations always have a positive common zero. The multiplicative inverse eigenvalue theorem over algebraically closed fields supplies no positive-real scaling guarantee. See [Rosenthal and Wang](https://arxiv.org/abs/math/0009163), [Holden's structural reduction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/references/holden-ie-extensions-2026-09-13/submitted/IE-28_verified_extensions/STRUCTURAL_REDUCTION.md), and the [original conjecture](https://doi.org/10.1137/S1064827595287456).
