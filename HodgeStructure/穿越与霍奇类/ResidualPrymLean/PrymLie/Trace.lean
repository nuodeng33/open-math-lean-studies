/-! First-order projective trace and finite checks. -/
namespace PrymLie
section
variable {R : Type} [Lean.Grind.CommRing R]

theorem affine_mul (s t x y r : R) (h : r*r = 0) :
    (s+x*r)*(t+y*r) = s*t+(s*y+x*t)*r := by
  grind

theorem affine_pow_four (s x r : R) (h : r*r = 0) :
    (s+x*r)^4 = s^4+(4*s^3*x)*r := by
  grind

theorem affine_inverse (e r : R) (h : r*r = 0) :
    (1+e*r)*(1-e*r)=1 := by
  grind

theorem projective_difference (s c b e r : R) (h : r*r=0) :
    (s+b*r)^4*(1-e*r) - (1+e*r)*(c+(s-c+b*r)*(1-e*r))^4
      = 2*e*s^3*(s-2*c)*r := by
  have hrem : c+(s-c+b*r)*(1-e*r) = s+(b-(s-c)*e)*r := by grind
  rw [hrem, affine_pow_four s b r h, affine_pow_four s _ r h]
  grind

theorem normalized_trace (s c b e r q A B t z z' : R)
    (h : r*r=0) (hc : c+t=s+b*r) (hz : z=1+e*r) (hu : z*z'=1)
    (ha : q^2*A=(c+t)^4*z') (hb : q^2*B=z*(c+t*z')^4) :
    q^2*(A-B) = 2*e*s^3*(s-2*c)*r := by
  have hi := affine_inverse e r h
  have hi' : z'=1-e*r := by
    calc
      z' = z' * ((1+e*r)*(1-e*r)) := by rw [hi]; grind
      _ = 1-e*r := by rw [← hz]; grind
  have ht : t=s-c+b*r := by grind
  rw [hc, hi'] at ha
  rw [hz, hi', ht] at hb
  rw [← projective_difference s c b e r h, ← ha, ← hb]
  grind

theorem trace_detect (s c b e r q A B t z z' : R)
    (h : r*r=0) (hc : c+t=s+b*r) (hz : z=1+e*r) (hu : z*z'=1)
    (ha : q^2*A=(c+t)^4*z') (hb : q^2*B=z*(c+t*z')^4)
    (hn : 2*e*s^3*(s-2*c)*r ≠ 0) : A ≠ B := by
  have h1 := normalized_trace s c b e r q A B t z z' h hc hz hu ha hb
  intro he
  apply hn
  rw [← h1, he]
  grind
end
end PrymLie
