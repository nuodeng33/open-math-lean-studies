# 204. Intermediate tied poles: forced profile and low compatibility

In the setting of 199 with 1<σ<3 and class-two order at least two,
consider tied outer poles with q a pole and t/q³ a unit. Do not assume
W or the rank-five minors are units. The class-three order is at least
σ+2 at odd residues, by the same low-D3 isolation as in 202. Use the
notation of 202, allowing general p,r,b. The H17 tie forces h≠0
(if h=0 its t slope forces k=0). Its order-σ relation is
`−64h + 3θ(2ph+k)=0`, θ the unit residue of t/q³.

The exact coefficientwise bounds of 202 still hold with general p.
H23 affine slope first forces a=3A/8. The H18 q-cubic
coefficient then vanishes at order two, so its t slope forces l=pA/4.
H19 affine slope next forces v=Ak/8. At this profile the two leading
H15 coefficients at order σ+2 are precisely A/2 times the leading
q-cubic and t coefficients of H17 at order σ. Thus H15 has no extra
initial obstruction here. This is a genuine dependency, not an
assertion about later terms. The high27 prefix gives u=Ah/4.

Write i for the order-two coefficient of d10. The exact low source
has R6 at order two and R11,R7,R3 at order σ+2. Their mixed terms
are between the first odd and first even layers; cubic terms have
order 3σ>σ+2, and later frozen odd forcing has order at least five
at these three odd rows. R9 and R5 at order σ are homogeneous in h,k;
the tilt in R9 has higher order. Replaying the exact leading-row
generator with this weight substitution gives
$$
 R_6=(Ar-8i)(4bp+p^4-6p^2r+3r^2)/8,\qquad
 R_{11}=-3(Ar-8i)(2hp^2-hr-kp)/4.
$$
If i=Ar/8, then R7=(A/4)R9 and R3=(A/8)R5 at their respective
leading orders. If not, on p=1 the two displayed rows force
b=−(1−6r+3r²)/4 and k=(2−r)h. The difference R7−(A/4)R9 has
coefficient 3h(3r²−4r+3) in i there and vanishes at i=Ar/8,
so r must have even degree. On p=0,r a unit, R11 already contradicts
i≠Ar/8. For p=r=0, the corresponding R7 coefficient is −4bh,
nonzero because b and h are units. Thus an odd candidate requires
i=Ar/8 across all quartic supports; this final low step also applies
to the faster-t profile in 202.

On p=1 and putting w=k/h, the b-resultant of R9,R5 factors as
`−2(r+3w²−2w)(3r³−6r²+9r−4)`. Hence an odd candidate must be
on the rational graph or the cubic. These are necessary supports,
not exclusions. The low initial equations plus the high initial
profile do not prove anything about higher-order compatibility.
No conclusion about total B parity follows.

Run `./replay-outer-beta3-early-tied-pin.sh` with Python, SymPy and
python-flint (the latter regenerates the low coefficient dictionaries).
