# 203. Class-one order one: a cubic obstruction at tied and faster t-poles

Keep the original β=3α hypotheses of 199 except for W invertibility,
and let the least class-one order be exactly one. At an odd-residue
place, the first part of 199 gives class-three order at least three:
D7 and C3 have this bound by high27, and the other class-three
forcing terms have orders at least min(3,3,5)=3, so a smaller D3
would again force the quadratic or the contradiction of 196.
Use general p,r,b and the same coefficient names as in 202, except
v is now at order three. Assume v_val(t)<0 and
v_val(t)≤3 min(v_val(q),0), where v_val is the valuation.

The raw H17 row at order one has q-cubic coefficient −64h and
t slope 3(2ph+k); every other coefficient has order ≥1.
If h=0 then its t-dominant coefficient forces k=0, impossible.
Thus h≠0.

## q has a pole

H23 is affine in q, and its coefficient at order three is
−10h(8a−3A); the constant coefficient has order ≥3.
Hence a=3A/8. H18 has q-cubic coefficient −64a+24A=0 at
order two, and t slope 3(−Ap+2ap+h²+l), so l=pA/4−h².
The H19 affine coefficient similarly gives v=Ak/8+15h³.

Now compare H15 at order three with A/2 times H17 at order one:
the q-cubic coefficients cancel exactly at these orders, but
the t coefficient of the difference is 40h³. More precisely,
divide actual H15 by an order-three element and H17 by the
compatible order-one element, then both by t; take residues.
All coefficients of the lower powers of q vanish in this
comparison, by the verified coefficientwise bounds and the pole
inequality. The leading q-cubic contributions cancel even when
q³/t is a unit; if it is not, those terms already vanish.
Thus the original equations force 40h³=0, contradiction.

## q is integral

At a t-pole H17/H18/H15 slopes give k=−2ph, l=p(A−2a)−h²,
and v=ph(10a−4A)+5h³/3. The full order-three residues of
H23/H19 then have a resultant in a equal to
(1600/3)h⁴(4q²−6pq+3p²). If p is a unit, q/p satisfies an
irreducible quadratic over Q in original ratio coordinates,
so the residue degree is even. If p=0 then q=0, and the
H23 residue is 40h³/3, contradiction.

The proof assumes neither a lower pivot nor an upper inverse.
It excludes odd contributions at order one for the stated rate
range across the quartic residue supports. The faster q-pole
at this order remains separate. This does not settle global
B-fibre parity. Run `./replay-outer-beta3-unit-odd-scale.sh`
with Python and SymPy for the exact raw coefficient and resultant checks.
