# 145. Finish the dominant simultaneous b,r ratio residue

Only three shifted cells remained after 144. In each put
rho=Jr, a=J²r³, b0=rho/a, c=q/b0, and L=(b/r²+1/6)/q.
These are original rational functions. The exact cone
generators imply a,b0,c have positive valuation and
the residue L=-7/81. Recover (b,r,J,q) by
  r=1/(a b0²), J=a² b0³, q=b0 c,
  b=(-1/6+L b0 c)/(a² b0^4).
The normalized W,P,Q,s0 chart then gives monomial
prefactor a b0^-2 for tau. Split by v(c) vs v(a):

* v(c)<v(a). Put a=u w, b0=v, c=u with u,v,w positive.
  Clear monomial factors. H19 and H18 reduced have
  invertible normal pivots in L,v, and their exact free
  axis at u=0 is L=-7/81,v=0 for all w. The formal H15
  reduced residual on that graph is divisible by u;
  its quotient has linear leading form proportional
  to 14u+45w. Thus actual v(w)=v(u), and the exact
  implicit pivot has v~(64/243)u at leading order,
  giving v(v)=v(u). The normalized W,P are units,
  normalized Q and s0 each vanish along that same free
  axis and have order exactly v(u) (verified first
  derivative after the exact elimination). The
  prefactor is u²w/v², so tau has order zero, not a pole.
  Divisibility by u in these claims follows from exact
  free-axis vanishing and formal uniqueness, not merely
  the finite jets.

* v(c)>v(a). The cone inequalities give v(c)<v(a)+v(b0).
  Use a=u,b0=v w,c=u v with all three positive. After
  normalization the exact three high rows vanish on
  the free v-axis L=-7/81,u=w=0. Their normal (L,u,w)
  determinant is nonzero at the origin: the second
  and third residual linear forms after L recovery
  are 64u−243w and w. Therefore exact Hensel uniqueness
  forces u=w=0 for any branch there, impossible.

* v(c)=v(a). Put c=a d with d a unit. At L=-7/81 the
  high19 L pivot is a nonzero multiple of d. After
  L elimination the linear high18/high15 determinant
  in a,b0 is proportional to d^4(7d−54)^2. The
  free d-axis is exact, so d must reduce to 54/7 or
  else no genuine lift. At this critical value combine
  each of the last two high rows with high19 to cancel
  its exact specialization at a=b0=0. Each result
  lies in (a,b0). Divide each by the smaller-order
  member of a,b0 on the corresponding strict or
  equal-order blowup chart. The two possible
  d-derivatives give nonzero rank for both strict
  orderings and cannot vanish together at any unit
  equal-order ratio (exact 2x2 determinant in the
  receipt). Along with H19 this gives rank two in
  (L,d). The normalized s0 and old guard T have
  unit (L,d) determinant and normalized original
  q slope at the center, so the exact q-elimination
  identity gives the same formal high solution. The
  divided equations still vanish on the formal guard
  graph by the exact identities in its fraction field.
  Hensel uniqueness forces s0 identically zero,
  excluded in the genuine chart.

Together with 144 this closes all eleven cells of the
shifted chart, and hence the 59 original cells with
B=b/r²=-1/6 forced by their intrinsic leading equations
in 143 (the extra Newton ray was treated separately
in 142). The remaining original br cells (other pole
ratios or B not forced), other simultaneous coordinate
patterns, and global parity remain open. Exact algebra,
not Lean.
