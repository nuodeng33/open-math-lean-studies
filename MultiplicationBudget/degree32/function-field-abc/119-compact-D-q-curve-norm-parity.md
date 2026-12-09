# 119. Exact q-pivot curve projection has one possible odd r degree

Scope: only H of bidegree (8,17) from 118, with W and the D J-pivot
nonzero. If the three high conditions admit a common q, the first
two exact q-resultants (19/18 and 19/15) are zero; remove W and
the J-pivot factors before projecting with H by b-resultants.
The exact characteristic-zero b-resultants have r-degrees 1912
and 2166. Their exact gcd has degree 1270 and squarefree part of
degree 219; the irreducible degrees are 6, 8, 26, 61, 118. The
factorizations and degrees are over Q, not degrees counted modulo
65537 or 65539. The 26 and 118 factors are coprime to the projected
guard norm; 6, 8 and 61 divide it. Sharing an r with a guard zero
alone does not permit discarding another b point above that r.

Only degree 61 can yield odd weighted pole degree on H. For each
other case, a genuine normalized branch above the original center
has residue field containing Q(r), of even degree over Q; hence
its residue degree and its weighted pole degree are even. This
argument does not assert the existence of a lift or that a pole
order is even by itself. The degree 61 case needs a same-b check
in the residue number field. Finite-field checks are scouts only.

The norm script saves an incremental exact gcd after each resultant;
the first two suffice for this necessary restriction. No third exact
norm, full materialization of the boundary, or result about non-H
inverse losses is claimed.
