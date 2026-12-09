# 149. Cell 132 is covered by the ratio-3/2 moving-W theorem

The original atlas ray is (3,2,-3,0). The saturated invariant
coordinates are x=b²/r³, y=b³J/r³, z=q. We only need four rows
of the necessary guard-leading torus ideal, of lengths 4,5,8,16.
With t*x*y*z-1 adjoined, exact lex reduction over QQ proves both
(12*x+1)^2=0 and (192*y-1)^2=0 in the quotient. Hence a center
over any characteristic-zero residue field has x=-1/12 and y=1/192.
The first value and the exact b/r pole ratio 3/2 put the place under
certificate 146, which excludes an odd pole with odd original
residue degree. This does not assert that all torus centers lift.

Replay mf25-br-cell132-exact.py using the guard-leading artifact
of 141. Six original b,r simultaneous-pole cells remain:
2,32,42,56,84,134. This is not a global full-chart parity result.
