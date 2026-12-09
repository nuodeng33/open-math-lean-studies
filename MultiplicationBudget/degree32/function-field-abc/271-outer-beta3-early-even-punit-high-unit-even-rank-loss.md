# 271. High e unit chart: even rank loss is impossible on the a=1 slice

Continue 268–270: p is a unit (normalized to p=1), e>2/3, q and t are units, and the residue field is finite of odd degree over the frozen generic field. Work on a=1 and assume the two even leading rows of 259 lose rank. This entry excludes that loss for **arbitrary remaining q**, not just the rational specializations studied before. It does not treat a=0 or the rank-two slice.

The original even-row calculation of 259 has exactly two projection factors at rank loss, the intrinsic cubic P3 and the intrinsic sextic P6. The sextic has even degree and cannot occur at the stated odd place. In the cubic case the low even rows force b=-r^2/2+2r-5/6 and i=0; the replay rechecks the substituted even equations modulo P3. The cubic is irreducible over Q and we do arithmetic in Q(r), represented as Q[r]/P3. Working in this field does not assign any degree to a normalization root or to an auxiliary variable.

From H18, solve t rationally in q,l,r; its coefficient 3(l+2) does not vanish by 268. Solve H,K by Cramer's rule from the fifth-order inhomogeneous high system. The pivot is nonzero by 268. Recover J,V from the original high equations. Substitute in the four original inhomogeneous low rows; each possible denominator is checked, over the cubic field, to divide a power of the product of q, q-1, 2q-1, l+2, the determinant numerator, and the t numerator. These guards are all nonzero by the chart hypotheses, 268, 269, and 270.

Over the cubic field the resulting numerator polynomials, after removal of guard factors, have total degrees 8,9,9,9 in q,l. An exact graded reverse lexicographic Gröbner basis has six degree-five members; the square-free guard product reduces to zero. Therefore no solution with the established guards exists. This is a characteristic-zero check in the actual cubic residue field, not evidence from a finite-field specialization. Both bounded resonances were independently excluded before this step.

The unresolved high-e unit cases include a=0 and a=1 with full even rank. Critical/lower e, other charts, global B-fibre parity and d(6) are unaffected.
