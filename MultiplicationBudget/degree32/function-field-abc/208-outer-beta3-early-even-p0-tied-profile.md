# 208. Tied early-even poles: the corrected initial equations collapse

Keep the active, later-odd, J0-unit hypotheses of corrected 206, with
p=0 and r a unit. Now q has a pole and θ, the residue of t/q³, is a
unit. The class-two minimum is e∈(0,2). By 205 the H18 leading equation
is −64a+3θl=0. If either a or l vanished then both would vanish,
and L6 would force i=0, contrary to the minimum. Thus a,l are units
at their stated order. Class-three has order at least e+3 as in 206.

Use the exact, corrected affine high rows with frozen U retained.
H23 has q coefficient −10a(8h−3U) at order e+3, so h=3U/8.
H17 at order three then forces k=0, and H19 at order e+3 forces
v=Ul/8. The original order-three R5 gives rU=8J0. The corrected
H15 initial tied combination is exactly U/2 times −64a+3θl,
so it vanishes; it is not a second elimination. These statements
follow from coefficientwise bounds 205/206, not substitution of a
pole into a bounded-series truncation.

The remaining even coefficient is i=ar/3−2bl/r from L6.
High27 gives u=2aJ0/r. At this profile the initial R11, R3 and prefix
row vanish identically, while the initial R7 is 2J0/r times L10
(at their respective order e+3 and e). Thus those low equations
do not supply a contradiction either. The even support condition is
`16abr²+(12b²+9r³)l=0`, as in 205 after the H18 tie is applied.
This is a dependence statement about these specific initial rows,
not a lift, an existence result for the original circuit, or a
parity exclusion. Other coefficient orders must be considered.

Run `./replay-outer-beta3-early-even-p0-tied.sh` with Python,
SymPy and python-flint. Its log must include both lines marked 208.
