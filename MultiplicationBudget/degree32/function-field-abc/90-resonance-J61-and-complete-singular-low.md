# 90. Close the last odd J-loss fiber of bounded singular low

On the active bounded p1/W-unit resonance, loss of the J0 coefficient
in the completed D=0 determinant forces its constant to vanish.
The exact r norm has irreducible degrees 1,8,19,61,6,3. Degrees 8,6
already have even residue. In degrees 1,19,3 the exact b-gcd is
guard-empty. The degree-61 case has exactly one linear b-gcd over
its residue field K. It is the same b,r as the previously guarded
t-loss case, but this lookup does not transfer the stronger guards.

Over K, D vanishes for every J0. The a-augmented minor is affine in s
with both coefficients constants in K and nonzero. Its unique s is
nonzero and all other augmented equations vanish at that s. Solve
the direct two even and three odd low equations with a free and
verify all six original rows exactly there. This works uniformly
in J0. In particular low even inputs and F are exact polynomials
in J0 and the free a. Use g for the free a in the checks below.

The exact high rows over K have the following leading degree
bounds before any reduction:
- H23,H19 are affine in J0,g,q separately, independent of t.
- H17 is affine in J0,t and cubic in q, independent of g.
  Its t slope T is affine in J0 and independent of q.
- H18 is affine in g,t and cubic in q, independent of J0.
All rational coefficient denominators are units at p=65537
and the simple split r root 13283. Work in the local DVR at that
prime of K. A polynomial of preserved total degree cannot
have a nonconstant characteristic-zero factor reducing to a
unit there: choose primitive factors over the DVR and use Gauss
and additivity of total degree. For a univariate resultant use
the same degree-preservation principle. These checks infer
coprimality, not numbers of lifted points.

If T and the g coefficient U of H23 are units, eliminate t with
H17 and g with H23 before saturation. The resulting two necessary
polynomials (from H19 and H18) in J0,q are coprime modulo the
specified prime. The H19 determinant has total degree at most 4
before reduction, and exactly 4 after reduction. Thus they are
coprime in K[J0,q]. Their common zeros are algebraic, and t,g
then are algebraic as well by their respective affine pivots.

If T=0, its nonzero slope fixes J0. At that J0, the high17
intercept retains its maximal q degree 3 over the residue field,
so q is algebraic. The reduced q intercept has constant gcd with
the two g slopes of H23 and H19. Consequently at least one slope
is a unit at every genuine q, which fixes g algebraically.

If T≠0 but U=0, also set H23's intercept to zero. Their q
resultant N is degree-two in J0 at the good split root, preserving
the exact upper degree bound 2. It is coprime to the q coefficient
of U, so q is fixed algebraically there. Substitute q via that
coefficient, and test N against the cleared g slopes of H19 and
of H18 after removing t. The three univariate polynomials have
constant modular gcd, and the proven degree bound for N transfers
this to K. Again some g slope is a unit and g is algebraic.

In every case f/s² becomes algebraic over Q, contradicting the
independent frozen generic label τ. No odd contribution arises
in the J-loss chart. With 88 and 89, the entire bounded active
p1/W-unit completed-low-singular chart is now accounted for.
The W-zero charts, other support assumptions, ordinary source
boundary, and unbounded parameters are not established by this.
