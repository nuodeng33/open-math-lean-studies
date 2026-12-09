# 270. Exclusion of the remaining high e q=1/2 resonance

Retain the active p-unit early-even/later-odd chart, p=1, e>2/3, q,t units, and a finite place of odd residue degree. The q=1/2 case with a=0 was excluded in 268; the a=1 case with zero coefficient A10 of b in e10 was excluded in 269. This entry treats a=1 and A10 nonzero.

Put D=3l^2+9l/2+7. D cannot vanish at an odd place because it is an intrinsic nonsplit quadratic; l+2 cannot vanish by 268. Recover H,K by the two verified high rows of 268. Recover i from H18 or, equivalently here, recover t in terms of i,l,r using the coefficient 3(l+2). Recover J,V from H17,H23. For reference, with P=2D the vectors are

    H=-(3l+2)/(16P),      K=(l-2)/(8P),
    J=-(4i+9lr-6r)/(16P), V=-3(11l^2+14l+24)/(16P).

Solve b from e10 using A10 and substitute in e6 and in the four original inhomogeneous low rows. Clearing denominators is safe with the three established guards. Replace i by (u+6l+6r-12)/2, so A10=u. The five necessary polynomials are made primitive, then any discarded factors are explicitly gcd factors of the guard uD(l+2); this cannot discard a possible solution with the stated guards.

The unsaturated exact rational Gröbner basis in (u,l,r), using graded reverse lexicographic order, has two generators of total degrees 3 and 1. The first power of uD(l+2) reduces to zero. Thus the simultaneous equations require that guard to vanish. This is an ideal-membership certificate over Q, not a reduction to a finite field, and contradicts the guards.

Combining entries 268–270, all q=1/2 residues in this high e unit chart are excluded, as are all q=1 residues by 269. This does not exclude generic q,t units, any critical/lower e regimes, or determine global parity or d(6).
