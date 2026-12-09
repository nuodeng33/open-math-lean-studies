# 118. Compact D inverse losses project to finite support

Scope: integral compact-source centers, W a unit and D=0, in
the ordinary high-row representation. This restricts possible positions;
it does not decide their residue or valuation parity.

Use the primitive determinant equation d1(b,r) J + d0(b,r)=0 from
117. If d1 vanishes at a center, d0 must also vanish; the nonzero exact
b-resultant has r-degree 119, with distinct irreducible support degrees
1, 3, 6, 8, 19, 61. Such support may still contain free J or q
directions; no assertion of finiteness of the whole fiber is made.
For r not causing both input polynomials to specialize identically,
b is also algebraic over Q(r).

On d1 W != 0, substitute J=-d0/d1. Rewrite s0=0 as q1 q+q0=0.
The exact common factor of q1,q0 is an irreducible H of bidegree
(8,17). Away from H, simultaneous pivot loss lies over the
b-resultant of q1/H and q0/H. The exact r-resultant has degree 163
and its distinct factor degrees are 3, 6, 60, 61 with
multiplicities 4, 5, 1, 1. The even-degree r factors already make
an even contribution under the necessary residue field extension rule.

On H itself, the reconstructed high equations cannot have a common q
root generically. Their q-resultant (row 19 versus row 18, degrees
2 and 4) does not vanish identically on H: after clearing d1
denominators, reduce at characteristic 65537, r=2, and let b be a
root of the degree-8 irreducible reduction of H at that r. The
computed J reconstruction uses nonzero d1 and W; both q polynomials
retain their original degree in q and their GCD is 1. A divisibility
by H in characteristic zero would persist at this point: normalize H
to a primitive integral polynomial (with nonzero reduction), and
use Gauss's lemma over Z localized at 65537 (or reduction after
clearing coefficient denominators whose reductions are nonzero).
Thus the two equations have no common q over the generic point of H.
Since the resultant is a nonzero rational function on the integral
curve H, its zero set in the ordinary affine guard is finite, and the
r coordinates are among finite algebraic support.

Reproduce after the preceding resonance and D-param-projection
inputs. The witness and partial exact projection logs are saved.
The modular finite-scout results for ordinary rank and residual
intersections are reconnaissance, not exact factor classifications.
No claim is made that a fiber over any identified closed point lifts.
