# 206. Corrected early-even p=0/r-unit profile with a faster t-pole

**Correction:** the earlier version dropped the frozen weight-three coefficient U
in the H23 affine slope. The replay wrapper also invoked the predecessor rather
than this check. The former exclusion of a q-pole and assertion of zero residue
for integral q are withdrawn. The corrected replay executes this section directly.

Keep the active tilt and later odd hypotheses of 205, p=0 and r a unit. The
minimum class-two order is e in (0,2); normalized D1 has order three with
coefficient J0 nonzero. Assume a t-pole with valuation strictly less than
3 min(v(q),0). By 205 the early profile has b=l=0, i=ar/3, a nonzero.
Class-three order is at least e+3: the exact high27 prefix puts D7,C3
at least there; the remaining D3 below e+3 would survive alone in R7 with
coefficient −3r². All mixed forcing is at least e+3, cubic forcing is
higher, and frozen class-three forcing starts at five.

The exact H17 and corrected H15 coefficients have orders at least three
and e+3, respectively. Their t slopes reduce to 3k, then 3v, so k=v=0.
The original R5 coefficient gives rh=3J0. The prefix gives u=a(U−2h),
and the original R11/R3 impose rU=8J0.

The H23 coefficient at order e+3 is **−10a(8h−3U) q**, with zero constant
term, not −80ah q. It vanishes identically on this forced profile. H19 at
that order also vanishes. These are necessary conditions only; neither a
q-pole nor any integral q residue is excluded on this evidence.

Run `./replay-outer-beta3-early-even-p0-fast-t.sh` with Python, SymPy and
python-flint for the exact raw coefficient and low-row checks.
