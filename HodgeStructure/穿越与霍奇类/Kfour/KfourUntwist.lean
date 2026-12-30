import KfourBuild

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]
variable {M : Model K R} {S : Stock M} {b f c u : R} {Q : ℤ}

def target (M : Model K R) (b c u : R) (m r : ℤ) : Prop :=
  ∃ (x : K) (s t : ℤ), M.rk x = r ∧
    (m:R) * M.ch₁ x = (r:R)*b ∧
    (m:R)^2 * M.ch₂ x - 2*(m:R)*b*M.ch₁ x + (r:R)*b^2 =
      2*(m:R)^2*(s*c+4*t*u) ∧
    (m:R)^3 * M.ch₃ x - 3*(m:R)^2*b*M.ch₂ x + 3*(m:R)*b^2*M.ch₁ x - (r:R)*b^3 = 0

theorem top_eq (H : Fabric S b f c u Q) {a m j s t : ℤ}
    (he : a*Q+30*s+100*t = m*j) :
    (m:R)^3*(6*j*f) - 3*(m:R)^2*b*(a*b^2+2*(s*c+4*t*u)) +
       3*(m:R)*b^2*(a*m*b) - ((a*m^2:ℤ):R)*b^3 = 0 := by
  have h : (a:R)*Q+30*(s:R)+100*(t:R) = (m:R)*j := by
    simpa using congrArg (Int.cast : ℤ → R) he
  push_cast
  linear_combination -((a:R)*m^2) * H.cube - 6*(m:R)^2*s*H.tangent -
    24*(m:R)^2*t*H.metric - 6*(m:R)^2*f*h

end Kfour
