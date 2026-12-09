# 249. Bounded cubic-even feedback strata are even or empty

Keep 246's active bounded early-even p0/r-unit hypotheses.
For 0<e<2/3, b,q≠0 and 12q²≠r, every finite original
residue degree is even; at D=0 the stratum is empty.
The second feedback stratum b=q=0,t≠0 is empty for
0<e≤2/3. Other bounded resonances remain open.

The bounds in 247 allow the same four unknowns and
linear responses as in 248, now read at 3+2e in R5,H17
and at 3+3e in combined R7,R11,R3 plus H23,H19.
At e<2/3 the frozen mixed terms are strictly later,
but quadratic- and cubic-even baseline terms contribute.
The replay computes them by successive exact quartic
division: subtract E times the previous quotient;
for the odd recurrence also subtract the two baseline
odd parts times the corresponding even quotients. Keep
the R5, R7 and R3 subtractions of 247. The high sources
are computed by exact coefficient weight bounds checked
at e=0,2/3. All source terms are proportional to U,
so harmlessly divide the sources and unknowns by U.

For bD≠0 eliminate the even pair and t. The three
augmented minors of 248 are homogeneous; upon putting
r=s², b=s³B, q=sQ in an auxiliary extension their
respective factors are s¹⁶,s¹⁴,s¹² and a⁴. The replay
checks this identity. In the normalized calculation
invert BQ(4B²+3)(12Q²−1). Exact rational Gröbner
reduction verifies that the augmented minor numerators
force P(B²)=0 where
```
P(X)=6746112000 X^8 -12409856000 X^7 -22449920000 X^6
     -19953446400 X^5 -13301573760 X^4 -7372535328 X^3
     -3412596744 X^2 -865616058 X -57572775.
```
X=b²/r³ equals B² and is intrinsic in the original
residue field, since b and r have normalization weights
12 and 8. The replay checks that P is primitive and has
irreducible degree-eight reduction modulo seven. Thus
the original field contains a degree-eight constant
extension over the rational generic frozen field:
irreducibility persists under purely transcendental
extension and the tower law yields evenness.
No degree from the auxiliary scale is counted.

For D=0, z=2b/(3r), the R11 augmented minor equals
131220 l⁴ z⁹(q−z). At q=z the R3 minor is
−393660 l⁴ z¹², nonzero, proving emptiness.

For b=q=0,t≠0, H17 gives the k correction a²/8.
Then solve R7 for the K9 correction at that weight.
H23 has residual −13a³/27, nonzero. At e=2/3,
the additional frozen sources in these three rows
are all zero (H23 because q=0), so the same argument
works. Equality with b≠0 requires both types of source.
