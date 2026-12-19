# A strict Gram test on the original three charts with low source degree

Use the ordered charts of [J44AA §2](../J44AA/README.md). Keep all 27
ordinary output slots at **one** target. The variables below are ordinary
affine coordinates on polynomial graphs isomorphic to the sources.
All degrees in this note count these coordinates with weight one, holding
the target fixed. [Height](HEIGHT.md) also bounds the degree of the
entries in the target, using a common denominator for all minors.

| chart | graph variables | quadratic equations | linear equations | test space up to degree |
|---|---:|---:|---:|---:|
| A | 42 | 38 | 4 | 20 |
| B | 46 | 42 | 4 | 22 |
| C | 51 | 47 | 4 | 24 |

The counts in this table are upper bounds on quadratic rows, with the
rest at most linear. Write \(F_i\) for the original output map,
\(u_i(x)\) for the graph coordinates as polynomials in its original
parameters, \(m_i\) for the column of all graph monomials through the
test degree (including 1). The following criterion has no genericity
test on the proposed witness.

**Theorem.** A joint open gap exists (\(d(6)=30\)) if and only if
there are a rational target y and three symmetric polynomial matrices
\(G_i(Y)\) over the rationals with
\[
  G_i(y)\succ0,\qquad
  m_i(u_i(x))^t G_i(F_i(x))\,m_i(u_i(x))\equiv 0
                        \quad(i=A,B,C).                           \tag{1}
\]
The identity is in the free original variables of each chart.
Each list may be replaced by a sublist containing 1, also for sufficiency.
For necessity one may take exactly \(\lfloor D_i/2\rfloor+1\) entries,
where \(D_i\) is the ordered generic complex degree of that chart.
One can choose these sublists over the generic field before looking
for a gap. Neither the degrees nor a primitive eliminant have to be
computed to check a proposed (1).

On a common Zariski open set there is also a dual formulation. In a
chart's real fiber algebra, a functional L with \(L(1)=1\) and
\[
                   (L(m_jm_k))_{jk}\succeq0                       \tag{2}
\]
exists exactly when the chart has a real inverse. For the full lists
it suffices that the fiber be finite reduced and the indicated q
separate all its points. Either sign of a half-difference remains in
the fiber. The relaxation is exact for **existence**, without claiming
every feasible functional is a positive measure on the real points.

## 1. The rank bound holds on every subset

Consider n equations \(f_i\) in n variables, at most quadratic with at
most s nonlinear equations. For a finite set S of distinct simple
zeros over the complex numbers let \(V_h(S)\) be the restrictions
of polynomials of degree at most \(h=\lfloor s/2\rfloor\).
Then \(2\dim V_h(S)\ge |S|\).
Indeed telescope \(f_i(U)-f_i(V)\) by replacing one variable at a time,
factoring out \(U_j-V_j\) in column j. The resulting square matrix B
has determinant of total degree at most s in both blocks together.
On two different zeros the vector \(U-V\) is in its kernel. On the
diagonal its determinant is the nonzero Jacobian determinant.
Thus evaluating \(\det B\) on \(S\times S\) gives an invertible
diagonal matrix. Split its monomials into those of U-degree at most h
and the rest. The first matrix has column space in \(V_h(S)\) and
the second has row space there, giving the bound.

For nonempty S the strict inequality
\[
                   2\dim V_{h+1}(S)>|S|                          \tag{3}
\]
follows already by adjoining \(qV_h(S)\) if a linear coordinate q
separates the points. Otherwise use all coordinates. Indeed equality
of consecutive spaces would make the space containing 1 stable under
multiplication by q (respectively every coordinate), forcing it to
be the whole function space by interpolation. This proves (3) even
without separation for the full lists. Simple zeros outside S and
behavior at projective infinity do not enter the argument.

## 2. Half the points plus one row suffice generically

At the generic fiber of a chart take any independent list of
\(\lfloor D_i/2\rfloor+1\) of the allowed monomials starting with 1.
It exists by (3). In the function field case the geometric action is
transitive by [joint monodromy](README.md), or just irreducibility
of the original source over the complex numbers. Write r for the
number of monomials. Take r columns of the evaluation matrix giving
an invertible minor. Every translate of this column set by the finite
monodromy group is again independent. A uniform translate meets S in
\(r|S|/D_i\) points on average. Therefore the restriction to **every**
nonempty subset S has rank greater than \(|S|/2\). Only finitely
many nonvanishings are required, so all persist on a common Zariski
open set (one can take norms of the minors in a splitting field).
It need not be true that arbitrary specializations of this smaller
matrix retain these ranks.

## 3. Why false positives cannot come from complex pairs

Suppose a nonzero real linear functional L on the finite reduced
fiber is nonnegative on the squares of our span, and there are no
real points. In split coordinates it has conjugate coefficients.
Restrict to the support S of the nonzero coefficients. On each
conjugate pair the real quadratic form \(L(f^2)\) is
\(2\Re(cz^2)\) with \(c\ne0\), of inertia \((1,1)\).
On S its largest nonnegative subspace has dimension \(|S|/2\)
by projection onto the positive space. The real dimension of the
restricted span equals the complex evaluation rank, by complexifying
the real evaluation on conjugate tuples. This contradicts (3) or §2.
A real point gives (2) by evaluation. A zero-dimensional algebra
of dimension zero has no normalized functional and causes no exception.

In fact on the indicated open set the products \(m_jm_k\) span the
whole fiber algebra. If a nonzero complex functional kills all these
products, its diagonal bilinear form on its support S is nonsingular
and makes the restricted span totally isotropic. Such a space is
contained in its orthogonal, again contradicting the strict rank.
This argument covers both the full and the smaller lists.

Write \(\mu(G)=m^tGm\) in the generic fiber algebra.
If no real point exists at a good real specialization, \(\ker\mu\)
contains a positive definite real matrix. Otherwise separating the
linear subspace from the open positive definite cone gives a nonzero
positive semidefinite matrix orthogonal to the kernel. This matrix
is \(\mu^*(L)\) in the trace pairing on symmetric matrices, contradicting
the nonzero-functional assertion just proved.

Over \(\mathbb Q(Y)\), elimination gives a rational basis of this
kernel that specializes to a basis off a proper closed set. If a joint
gap exists, choose a rational target y inside it avoiding all these
exceptions. At y the coefficients of the three positive definite
combinations can be approximated by rationals, preserving strict
positivity. Clear the denominators by squares nonzero at y. The
resulting generic identities pull back to polynomial identities
on the original sources since their coordinate rings are domains.
Conversely (1) excludes the entire real images from a neighborhood
of y, since a positive definite matrix stays positive definite
there and the constant monomial prevents a zero column of values.
This also excludes the closures. Apply the [full target
reduction](../J43/README.md).

## 4. Counting the nonlinear rows without elimination denominators

Use \(E=\langle1,X,X^2,X^4\rangle\),
\(V=\langle X,X^2,X^4\rangle\), \(L_8=\langle 1,X,\ldots,X^6,X^8\rangle\).
In each graph make
\(g=\chi+Af+Bd-2AB\) an auxiliary coordinate with one equation.
All coefficient comparisons below are in X.

**A.** Put \(R=T+\nu D_0\). Its coefficients at \(8,6,5,3\)
are free in place of \(\nu,t_6,t_5,t_3\) by triangular translation.
Write
\[
 M=R(X^4+\alpha X^2+\beta X+\gamma)+Z',\quad
 N=qR+j'D_0+n,\qquad Y=M^2-N^2+rR+s'D_0\bmod E.
\]
Here \(Z'=Z-\gamma\nu D_0,\ j'=j_0-q\nu,\ s'=s-r\nu\).
Replace the eight \(Z'\) coefficients by the corresponding free M
slots. Add the other seven M coefficients at \(14,13,12,11,10,9,7\),
defined by the displayed product. The top two are linear.
Keep \(N_{12}=q\) and the three V slots. Add the seven coefficients
at \(10,9,8,7,6,5,3\) by the N formula, keeping \(j'\) independent.
The 27 output equations have linear rows at 30 and 29. Thus the
number of nonlinear rows is at most \(1+5+7+25=38\).

**B and C.** Use the actual D and M of J44AA. Replace the three free
V coefficients of N by those of N itself after the translation by
\(qD\), and do the same for the constant in B. Adjoin \(N_6,N_5,N_3\)
by the three equations \(N_i=qD_i\). C has no free additive
constant, so also adjoin \(N_0=qD(0)\) with its own equation.
Including g gives four nonlinear rows in B and five in C.

* B uses \(P=M+N,\ Q=M-N,\ S=DQ+F,\ Y=PS+\beta D\bmod E\).
  S is monic of degree 20 with zero slot 19. Take its E slots in
  place of F. Add its other 15 slots below 19, by comparison with
  DQ. Slots 18 and 17 are linear. This costs \(4+13+25=42\).
* C uses \(S=M^2-N^2+\kappa D+F,\ Y=DS+\beta M\bmod E\).
  S is monic of degree 24 with zero slot 23. Take its E slots in
  place of F. Add the other 19 slots below 23, with slots 22 and
  21 linear. This costs \(5+17+25=47\).

All changes have polynomial inverses on their graphs. The added
coordinates are solved by triangular unit equations, so a simple
inverse stays simple. No sign, ordering or open guard has been
imposed on the graph. The table concerns these lifts only. It
does not give a small matrix dimension or a bound of 24 on total
degree after substituting the original coordinates.

## 5. Verification boundary

Run `python -B gram.py` here with python-flint. It checks the actual
source substitutions as polynomial identities, the graph row counts
and the minimum number of linear rows. It also tests the strict
half-rank step on a small reduced complete intersection, including
a subset where the non-strict bound is attained. These checks do not
construct the three positive matrices of (1), prove they cannot exist,
or decide the MF-25 question. This is a classical argument without
new Lean code.
