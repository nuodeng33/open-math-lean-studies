# 85. Two-drift normal form for the bounded active resonance

Retain the original equations of 81 and class-three inputs O(η⁵).
Use the following simultaneous shifts, with unadorned variables on
the right denoting the new coordinates:
  (a,l,i)_raw=(a+3A/8,l+pA/4,i+rA/8),
  (h,k,J0)_raw=(h+3U/8,k+pU/4,J0+rU/8),
  u_raw=u+Ah/4+Ua/4+3AU/32,
  v_raw=v+Ak/8+Ul/8+pAU/32,
  F_raw=F+7AU/8.
The odd drift is the infinitesimal effect of x^3-translation on the
quartic support, but these claims use exact coefficient identities
and do not assume that this rational coordinate transformation
globally preserves the circuit.

Let L^0,H^0 be the raw low/high rows with A=U=0. The exact residuals
between the shifted originals and L^0,H^0 are zero except:
  low7: [A(L9^0+νρ)+Uρ]/4;
  low3: (A L5^0+U L6^0)/8;
  high15: (A H17^0+U H18^0)/2.
Also ρ=R2[10] is unchanged. Thus on the solution system only one
additional term survives: (Aν+U)ρ/4 in low7. This explains why a
change of F alone failed and why the ordinary zero-feedback result
has the translated frozen scalar.

On the active chart with νρ(Aν+U)F nonzero, divide even variables by
ρ, odd variables by νρ, and the class-three variables and F by νρ².
The normalized even response and ninth-row feedback are both 1.
Put s=(Aν+U)/(4νρ), τ=16ν F/(Aν+U)² with the translated F.
Low7 has one normalized forcing s, and the new frozen response
satisfies F_normalized=τ s². All other normalized rows have no
original frozen coefficients. This reduces the active calculation
to one generic parameter τ and a square in the response variable.
It does not itself prove parity: finite supports, orders at s=0/∞,
and exceptional pivots still need proof.

For any irreducible characteristic-zero component whose normalized
curve admits nonconstant τ=f/s², use the pole divisor of τ:
a place contributes an odd summand only if its residue degree is odd,
v(f)<2v(s), and v(f) is odd. In particular, a zero of s where f is
a unit contributes an even pole order without counting any finite
solutions. Common zeros, poles of f, and places outside the affine
pivot chart cannot be discarded. A similar statement with f=0 or
constant τ says nothing about the generic τ fibre.
