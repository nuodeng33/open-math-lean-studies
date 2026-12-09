# 184. A square-class reduction on the singular odd low block
Use the F-free chart of 183, with at least one A pivot nonzero, det U=0, and the active, p1 first-layer assumptions there. After the prefix and the odd recovery the low row 7 gives s=s0+sF·F. At fixed even parameters, sF depends only on b,r. Write the coefficients of u,v,F in row 7 as C_u,C_v,C_F. The possible numerator of the negative of sF after the A_j pivot is A_j(C_F+C_u/3)−C_v B_j. If the slope in s vanishes, both numerator expressions vanish: their proportionality follows from det U=0 and one nonzero A_j.

The gcd of the two b-resultants of the odd determinant with those numerators is, up to scalar, an irreducible degree-eight polynomial in r. The portable replay checks the exact identity and irreducibility. Therefore sF=0 has even **original** residue degree (as in 183); there is no hidden normalization-root extension. At every odd-degree candidate the affine low response has genuinely nonzero F slope.

The freeze F=τ(s0+sF·F)^2 is then a quadratic in F with discriminant
[
  1-4	au s_0 s_F.
]
This yields a precise square-class target for the higher reconstruction. If the other high conditions leave a parameter field K independent of τ, with s0,sF in K and s0sF nonzero, the displayed discriminant is nonsquare in K(τ): it has one simple finite zero. The quadratic extension then has even degree. This conclusion is conditional: if higher constraints already introduce τ into K, a square may appear there; if s0=0 the s≠0 root is rational in τ. Nor may one disregard the remaining high rows when applying the quadratic. The reusable result here is the nonvanishing of sF on odd-residue candidates and the explicit square-class criterion, not full parity of the F-free chart.

Replay with `bash replay-outer-beta3-low-rank-split.sh`.
