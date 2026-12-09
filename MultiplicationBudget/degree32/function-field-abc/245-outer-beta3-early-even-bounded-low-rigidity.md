# 245. Low-row rigidity on the bounded early-even p0/r-unit chart

On the active p0/r-unit chart of 205 let q,t be integral,
let the early even minimum satisfy 0<e<2, let all odd slots
have order at least three, and suppose J0 is a unit after
its normalization. Write a,l,i for the order-e even
coefficients and h,k,J0 for the order-three coefficients
of d3,d7,d11. Assume in addition v(R10)>2. Let U be the normalized frozen coefficient
of Y3. The original, q,t-independent low rows force
`r U=8J0,  h=3U/8,  k=0`,
and the first class-three coefficients satisfy
`u=aU/4,  v=lU/8`.
The assertion includes both low rank-loss loci. It is a
rigidity reduction, not a parity or emptiness result.

First, the high27 prefix gives v(d5)≥3+e and
u=a(U−2h) at that order, since 3+e<5. For the remaining
class-three slot d9, the exact monic low row R7 has
coefficient −3r² at residue for its linear term. If its
order were <3+e only this term could contribute:
one class-one odd slot needs an even slot to enter
class three, and cubic odd terms have order ≥9.
The quartic slots have class zero, so their higher
terms do not move a class-one slot into class three.
Thus v(d9)≥3+e. These class bounds justify taking the
same monic-division coefficient polynomials of 205
at weight e in R6,R10, weight three in R5,R9, and
weight 3+e in R3,R7,R11: an extra even factor adds
positive order, additional odd factors lie above the
target, and Y2,Y5 are above e and 3+e respectively.


At a bounded place the exact low tilt relation does
not by itself prove that pure order-three R9 is zero.
The conclusions of this note are for the subchart
`v(R10)>2`, equivalently v(R9)>3 under the unit tilt.
In general the order-three equation couples h,k to an
additional free tilt coefficient; none of the conclusions
below should be inferred without this hypothesis.
This condition does not affect the order-e equation
R10=0 used in all early-even branches.

Set D=4b²+3r³ and W=12b²+r³. The two linear systems,
R6,R10 in l,i and the pure order-three R5,R9 in h,k,
have determinants −3rD and −3r²W. Eliminate v in R7
and u by the prefix.

* If DW≠0 then a≠0 by the first pair. After solving both,
  R3 and R11 are unit multiples of a(rU−8J0) times,
  respectively, −560b⁴+312b²r³+117r⁶ and 40b⁴+9r⁶.
  Their resultant in b is 16776010654617600 r²⁴.
  Thus rU=8J0, and the solved pair fixes h,k as claimed.
* If D=0 then b is a unit, W≠0, a=0, and l≠0.
  With z=2b/(3r) one has r=−3z²,b=−9z³/2; no new
  square root is chosen. The solved odd pair and R11
  give −21l z(8J0+3Uz²)/8=0, so they give the same
  rU=8J0 and the same h,k.
* If W=0 then D≠0 and a,b are units. The compatibility
  of the odd pair already gives rU=8J0. With z=b/r
  one has r=−12z²,b=−12z³. Use the first odd equation
  to express h in k. After solving the even pair the
  R11 coefficient is −1336 a k z³, so k=0 and h=3U/8.

The prefix now gives u=aU/4, and the solved R7
gives v=lU/8 modulo the already zero even R10 row.
On this profile the bounded leading H17,H19,H23
vanish, and H15 for D≠0 is a multiple of the early
determinant of 205. The leading equations alone thus
do not finish the bounded support. A next obligation
is either to justify the extra tilted order or keep
its possible order-two coefficient in the elimination.
