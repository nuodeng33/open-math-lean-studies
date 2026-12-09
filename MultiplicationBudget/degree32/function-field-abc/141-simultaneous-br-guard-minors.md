# 141. Additional exact guard minors remove fifteen atlas cells

Use s0=a q+c, and the previously determined old guard polynomial
T independent of q. For high row H_i of q-degree d_i the
cleared evaluation a^d_i H_i(-c/a) is exactly divisible by T.
Write its quotient B_i, and divide the complementary polynomial
a^d_i H_i(q)-B_i T exactly by s0, obtaining A_i. These identities
are polynomial; they do not require a nonzero q slope on the
actual branch. Along a true branch H_i=0 and s0 is not
identically zero, so all A_i B_j-A_j B_i vanish. It is safe to
saturate by the named generic regular chart guards. In this
certificate no additional a saturation is used.

Test these three necessary polynomials on the remaining atlas
cells. For each, the per-J/q upper-face pruning for positive
b/r pole weights keeps the exact 1453,1604,2781 monomials.
A minor is used on a whole atlas cell only if some retained
monomials maximize at all of its generating rays; hence its
initial form is uniform on the relative interior for positive
b/r weights. This test is valid even if some of the cone rays
outside the positive b/r region would have used a larger
untruncated support. Keep a minor unused if the test fails; do
not exclude the cell for that reason.

The rational torus checks with the sound extra leading forms
exclude another 15 cells. From 181 necessary cells initially,
98 are excluded and 83 remain (one time-capped). These are
faces/regions, never numbers of actual branches.
