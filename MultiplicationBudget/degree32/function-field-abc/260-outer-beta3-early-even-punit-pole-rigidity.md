# 260. The rigid odd first layer on all p-unit pole rates

Use the original later-odd, early-even, active-tilt hypotheses of
205 and 259, with p a unit and at least one of q,t a pole.
In p=1 coordinates all such places either have even residue degree
by the pure-i condition below or satisfy
[
 h=3U/8,quad k=U/4,quad J_0=rU/8,quad v=Ul/8.
]
In the original coordinates k=pU/4, and the other formulas have
the same form. No assertion about parity for the latter places is
made yet. The conclusion does not require a pivot of the original
mixed low matrix to be invertible.

The order-e input vector (a,l,i) is nonzero and satisfies the two
homogeneous even rows e6=e10=0. Use the polynomial support and
coefficientwise bounds after eliminating d5 by high27 and setting
v(d9)≥3+e (259): H17 has coefficient order at least three, and
the corrected H15, H19, H23 have coefficient order at least 3+e.
In particular, on a strict pole the dominant term is the indicated
q³ or t coefficient in H17/H15 (support 1,q,q²,q³,t). For H23/H19
the support is 1,q. Higher terms of any input do not affect these
least-possible-order coefficients. The same coefficientwise bounds
permit taking both surviving terms on a tied pole.

For any rate where a=l=0, the original even rows force
b=3r−2 and 3r²+6r−7=0 since i is nonzero. Here r is the
intrinsic residue r/p², not the residue of an adjoined scale.
The quadratic discriminant 120 is nonsquare over Q and remains
so over the purely transcendental frozen base. Thus these finite
places have even degree by the tower law.

* If q³ strictly dominates, H18 gives a=0 and H17 gives
  h=3U/8. Outside the pure-i case l≠0. After subtracting the
  universal solution of the four mixed low rows (259), normalize
  l=1 in the linear homogeneous difference system (replace i
  by i/l). The two even rows and all three-row minors in the
  remaining unknowns k,J0,v generate the unit ideal over Q.
  Consequently the difference is zero over any characteristic
  zero residue field.
* If t strictly dominates, H18 gives l=−2a. The exact t slopes
  in H17 and corrected H15 give k=U−2h and v=10ah−4Ua.
  If a≠0, normalize a=1 after scaling i,l,v by a; the low
  matrix is now in h,J0. Its two-row minors together with the
  even rows generate the unit ideal. The universal profile
  satisfies both pins, so uniqueness gives the stated profile.
* On tied poles H18 gives −64a+θ(6a+3l)=0 with θ a unit.
  If a=0 then l=0, already treated. Otherwise the q slope of
  H23 pins h=3U/8. The q³ part of H17 then vanishes and its
  t slope pins k=U/4. The q slope of H19 pins v=Ul/8. In the
  remaining mixed equations only J0 is unknown; at least one
  of its four coefficients is nonzero because their ideal
  with the two even rows at a=1 is the unit ideal.
  Again the universal profile is the unique solution.

The replay regenerates the original low data, checks the exact
leading high coefficients and computes the three unit ideals over
Q (not just reductions modulo a prime). Run
`./replay-outer-beta3-early-even-punit-pole-rigidity.sh` with
Python, SymPy and python-flint. This gives a common starting point
for higher-order corrections across all pole rates. The bounded
chart, the lifts outside the pure-i locus, total parity and d(6)
are not settled by this result.
