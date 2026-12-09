# 162. No remaining vertical curve on a zero-coordinate stratum

In the notation of 161, suppose the two base coordinates are
constant on a source curve, and the eliminated coordinate is
transcendental over their field. Each coefficient of the three
specialized high polynomials in the eliminated coordinate would
then vanish at the base point. Use these coefficients as exact
plane polynomials. For each base coordinate we eliminate the
other one between a shortest coefficient and each of the others.
Any simultaneous coefficient zero must annihilate their univariate
resultant gcd. Compute those gcds by exact rational arithmetic.

Adjoin both univariate gcds to all coefficient equations and
one inverse equation T*W=1. Exact QQ Gröbner reduction yields
the unit ideal in all four coordinate strata. This excludes
every such vertical source curve satisfying W nonzero, including
over algebraic constant fields. Neither modular viability
nor a heuristic Gröbner timeout was used as evidence.

Together with 161 this closes the identically zero original
coordinate functions in the established ordinary guarded pencil.
It does not close separate failed-pivot charts or prove that
this pencil accounts for all original B solutions.
