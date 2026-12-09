# 158. The J,q cubic center has no genuine tangent

For the odd-residue center from 157 choose the unique lift
rho of its r residue satisfying 3rho³−6rho²+9rho−4=0.
The root is simple in characteristic zero, so this uses
Hensel in the original completion with no residue extension.
Use X=b−(2rho−rho²/2−5/6), Y=r−rho, u=1/J and v=1/q,
all of positive valuation when nonzero. If X=Y=0 identically
then W=0 identically (exact constant term), excluded.

Clear J,q Laurent monomials separately in each high.
Compute exactly over the cubic number field. For each
high equation every support term is dominated componentwise
by a monomial in X,Y only, of degree 2,2,3 respectively.
All three homogeneous leading forms have nonzero pure Y
coefficients. If v(Y)<v(X), H19 already has a unique
nonzero leading monomial, impossible (including X=0).
Otherwise X is nonzero and use the original X-normal ratio
Y/X in the valuation ring. Every nonminimal term has
strictly larger order than its monomial dominator, so
after division by the respective power of X the residue
must be a common root of the three homogeneous leading
forms evaluated at X=1. Their exact univariate gcd in
the cubic field is 1. This rules out every actual branch
at the cubic center, regardless of the rates of J and q.

The remaining sectors of the all-pair fan scan are cells
11 and 12 only. Global generic parity and d(6) remain open.
