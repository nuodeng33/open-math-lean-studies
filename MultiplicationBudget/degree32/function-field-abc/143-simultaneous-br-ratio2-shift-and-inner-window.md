# 143. Shift the dominant simultaneous ratio and close the inner q windows

Among the 83 cells surviving 141, 61 have fixed pole ratio
v(b)=2v(r). One of those was the exceptional q-unit ray of
142. Of the other 60, exact Laurent initial elimination in
the saturated lattice now forces the original residue
B=b/r²=-1/6 in 59; the remaining cell has unconstrained B.
These are not counts of actual lifts.

With B=-1/6 in the residue, substitute B=-1/6+Z,
b=(-1/6+Z)r², with v(Z)>0. The exact expansion has
integer Laurent exponents in (1/Z,r,J,q). The seven
Newton polytopes give a certified new fan via the same
integer extreme-point check, with 67 facets and 158
vertices. It has 64 possible high cells at the two
positive pole weights, of which 37 can give a tau pole
or require a leading s0 cancellation. Laurent Gröbner
checks remove 16, leaving 21. The additional universally
valid regular guard minors of 141 remove ten more,
leaving 11 for this shifted chart. Minors are shifted
in groups of fixed original r exponent and J/q powers;
keep the first nonzero Taylor coefficient in Z for
each group because v(Z)>0. Uniformity per cone checked
as before. The shifted 11 are a new cover, not a
one-to-one relabeling of the original 59.

Within the shifted chart consider v(r)=-2n, v(J)=3n,
so h=Jr has positive order n and U=1/(J²r³) is a unit.
For small q relative to h, let q=v, h=u v (u,v both
positive valuation), equivalently 0<v(q)<v(h).
For a modest pole of q, let q=1/v,h=u v² with u,v both
positive valuation, equivalently -v(h)/2<v(q)<0.
In both inner ranges leading constraints force U=-592/189
wherever a pole still requires the s0 cancellation; the
implication from the corresponding shifted cell should be
checked before using the local exclusion. Normalize the
transformed two high equations and (s0,T) by common monomials.
For the q-pole window their normal B,U determinants are
units at B=-1/6,U=-592/189,u=v=0. For the q-zero window
the first normal appears to lose rank, but replace high18
by its exact combination with high19 canceling their v=0
forms, divide by v, and likewise replace s0 using T;
the replacement multipliers are units, and the two
normalized normal B,U determinants are units again.
The coefficients and transformations are exact.

For clarity, prove the implication at these centers by
formal implicit graphs. Over Q(v) their (s0,T) graph agrees
at u=0 with that of 142 with the corresponding q and h
substitution. The actual q slope of s0 on that graph is
not identically zero: its first coefficient in h is a
nonzero rational multiple of 1/q from 142. Because both
normal determinants are units after the local forms
above, the same formal graph exists over Q[[u,v]]. The
identity from q elimination in 142 shows all highs vanish
on it over the fraction field, hence identically over the
two-variable formal ring, before making any specialization.
Hensel uniqueness now matches the high graph to the
exact excluded s0=T graph. Do not use this to discard
other U residues or the boundary q rate equalities.
