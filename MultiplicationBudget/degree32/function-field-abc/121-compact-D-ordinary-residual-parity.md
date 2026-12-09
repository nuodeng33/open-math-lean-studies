# 121. Ordinary residual intersections off C cannot contribute odd degree

Use the ordinary W-, J-pivot-, q-pivot-unit chart of 117 and write
the three projected high equations as C U19, C U18, C U15.
Off C, all three Ui must vanish. The first exact b-resultant
(19/18) has r-degree 1059 and irreducible factor degrees
3,3,6,60,61,252. The degree-252 factor cannot divide the two
other b-resultants: at primes 65537, 65539, 65543 its reduction
retains its degree and fails divisibility of their GCD. This
is a rigorous exclusion over Q: the candidate primitive factor
has unit leading coefficient at the prime, so divisibility
would persist after reduction of integral quotient division.
Use of the reduced exact Ui ensures that no representation
choice changes these resultants.

Degrees 6 and 60 are harmless by the even-residue-degree
argument of 119. At the three odd r-factors, over each
number field Q(r), specialize the Ui and take the common
gcd in b. At a good residue place of 65537 the first Ui
retains its actual degree over that number field. The
multiplication rank bound of 120, now for the map
u -> (U18*u,U15*u) on Q(r)[b]/(U19), bounds the dimension
of the common kernel, i.e. the degree of gcd(U19,U18,U15).
The respective upper bounds for r degrees 3, 3, 61 are 0,4,2.
The degree-zero case is excluded. For the other two, the
monic polynomial reconstructed through finite primes is
verified by exact division to divide all three Ui and the
guard W*d1*q1. The attained rank bound proves it is the
full common gcd. Consequently neither odd factor supports
an allowed ordinary residual intersection.

This closes parity for the ordinary *off-C* intersections,
not the rank-loss points on C or the J/q inverse exceptions.
