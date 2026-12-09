# 230. The strong-q ridge fixes two next-order input corrections

Keep all hypotheses and the necessary ridge of 229, including
γ≥2−e and 0<e<2/3. Write f=(2+e)/4, δ=f−e, ρ=t/q³,
and define the *exact* differences
K7=d7−pY3/4 and K9=d9−d6 Y3/8. Then
`res(K7/(d2²Y3))=11/48`,
`res(K9/(d2³Y3))=−5/4`.
In particular their orders are exactly 3+2f and 3+3f.
These are forced asymptotics, not an assertion of a lift.

All coefficients of the lower q powers of H17 have order
≥3 by the earlier exact checks. After division by q³
they gain at least γ≥2−e, putting them strictly above
M=v(m)=5−f. The cubic coefficient is −8m. Thus ρ T17
has the lead 8m. Since S>5 and λ leads with −10d2,
m leads with Δ/(10d2). By 229, ρ d2³Y3 has the lead
(64/25)Δ. Therefore T17/(d2²Y3) has residue 5/16.
On the other hand the exact t slope T17, after writing it
in m, is 3K7−(3/8)d2²Y3 modulo order >3+2f. The replay
checks this strict estimate for the constant remainder
at affine endpoints f=0,2/3; the higher powers of m
are integral and have order >3+2f because
5−f>3+2f. This gives the first residue.

For B1 use the exact expansion in K7,K9,m. The coefficients
of K7,K9 are respectively −6d2+2Y2 and 2, and neither
changes with m. On the ridge the rest is
(9/2)d2³Y3−(3/4)d6 m modulo order >3+3f.
For this estimate the replay assigns d6 order e=4f−2
and m order 5−f, and verifies every affine term at
f=1/2 and 2/3 with strictness at at least one endpoint.
By 229 and the lead of m, the ratio d6 m/(d2³Y3) has
residue 5/6. Since B1=−B0/q lies above order five,
taking the order-(3+3f) residue forces
2 res(K9/(d2³Y3))+9/2−6·11/48−(3/4)·5/6=0.
This proves the second residue in the original field,
without using an auxiliary root of a scale.

Run the 230 replay for the exact coefficient checks.
Together the two corrections can be substituted into the
original low rows on this ridge. Neither these corrections
nor 229 gives a square-class or global parity conclusion.
