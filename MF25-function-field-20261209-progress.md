# MF‑25: even degree of the ordinary guarded one-parameter pencil

Independent function-field ABC research track; scope is the p=1 active pencil. Global generic B parity and d(6) are not claimed. The local proof/certificate source snapshot at this point is cfdada90ec5feace97acba3fa3f56ce01f1232a6.

## Statement

On an integral one-dimensional component of the normalized QQ pencil with nonconstant tau and original W,D nonzero as functions, the field degree over QQ(tau) is even. This includes the high-pivot alternatives inside the stated pencil. An even degree for the chart does not show that the chart represents every B solution.

## Ordinary high pivots

The reduced frozen equation gives tau = c W P Q / s0^2 with a nonzero rational c. On the projective normalization the degree is the sum, over poles, of pole order times residue degree over QQ. The ordinary affine charts, boundary charts with W or D zero in residue, single-coordinate poles, and simultaneous coordinate poles were checked separately. Identically zero source coordinates are covered by exact resultants and coefficient ideals; surviving constant quadratic fields have even residue degree. The auxiliary t-pole case with integral original coordinates and W,D units is checked by the leading t17 and t18 coefficients and the frozen constant. All resulting pole contributions in the guarded chart are even. Local certificates 140–164 record these steps and limitations.

## Identically lost high pivots

For t17 identically lost, the t17 J inverse either holds and yields coprime plane resultants or fails on three small projected fields. Guard exclusions and exact low-degree field gcds remove the odd alternatives; see local certificates 165–167. For s23 identically lost, the two coefficients of that row are affine in q. Reconstructing q in either inverse chart excludes varying plane projections by pseudo-gcds over the possible plane factors, since each common divisor lies on the guard. Cases with both q slopes lost and the finite base alternatives reduce to even residue degree or a guard obstruction, except the degree-35 field.

In that final field the free-J conditions give one linear b-gcd. At its root the s recovery determinants are still nonzero polynomials in J, so J cannot vary. For the constant-J branch, the effective b degrees 16,32,28 are preserved at the simple split residue r=60636 modulo 65521. The common modular b-gcd has degree two. Exact characteristic-zero derivatives give root multiplicities 2,4,3 at the known b value, attaining the upper bound and excluding any other b. At this b the frozen constant and both necessary s coefficients of high19 have exact J-gcd 1. The existence of a modular residual root alone is not used to exclude a characteristic-zero branch. See local certificates 168–170.

This is an exact algebraic proof checkpoint, not a Lean formalization. Low guards identically zero, other outer normalization domains, and the identification with all generic B components require separate proof. The archive transfer is tracked separately from this text commit.
