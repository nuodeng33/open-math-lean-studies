# 187. No active outer pole on the regular p0/r-unit chart
Use the p0/r-unit first-layer normalization of 99, active feedback and W,D units. Assume the first-layer order bounds required by 172–173, now with p=0. The exact weight calculations used there hold with p arbitrary before specializing; the high coefficient limits and the low q/t independence continue to apply. An auxiliary eighth-root scale is allowed here, since we prove nonexistence over even that extension and do not infer original residue parity from it.

On the normalized chart form H15+tH23 before independently clearing any row. The four rate cases use the same selected coefficients as in 176 and 179. For unequal rates use high17 to determine J0 and for the tied rate use it to determine t/q³. The replay excludes first-pivot loss: in each unequal case the slope and intercept have constant gcd in b; at the tied rate their J0-resultant is supported on the forbidden W factor 12b²+1. These are exact rational identities.

Then solve s by high18. For each unequal rate its slope and intercept have constant gcd. In the tied case its slope is supported on b=0 or the same W factor; at b=0, the high18 intercept and high23 are coprime in J0. So no loss of this second pivot can occur in a genuine solution.

After these two reconstructions remove only factors invertible on the chart, including the nonzero numerator of s. For unequal rates the remaining necessary equations restrict b to a finite set; for integral q this uses the q-resultant of high19/23. On the tied rate the necessary two-variable equations have joint gcd 1 in Q[b,J0], hence b,J0 belong to a finite algebraic set. In all cases the frozen τ coefficient is a unit under the retained conditions, forcing generic τ algebraic, a contradiction.

Replay `bash replay-outer-beta3-p0-regular.sh` to verify all algebraic steps. This does not cover W,D or feedback losses, the r-nonunit base chart, or the global B parity.
