import KfourSpan
import Mathlib.Tactic.LinearCombination

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]
variable {M : Model K R}

structure Fabric (S : Stock M) (b f c u : R) (Q : ℤ) : Prop where
  first : S.available b
  availableC : image M 0 0 (2*c) 0
  paired : pair_span S (2*u)
  shifts : triple_span S f
  cube : b^3 = 6*(Q:R)*f
  tangent : c*b = 30*f
  metric : u*b = 25*f

variable {S : Stock M} {b f c u : R} {Q : ℤ}

theorem begin_rank (H : Fabric S b f c u Q) (a m k : ℤ)
    (hk : a*(1-m) = 2*k) :
    image M (a*m^2) (a*m*b) (a*b^2) (6*(a:R)*m*Q*f) := by
  have he : (a:R)*(1-m) = 2*k := by
    simpa using congrArg (Int.cast : ℤ → R) hk
  have o : image M 1 0 0 0 := by
    have hz := S.get S.zero
    simpa only [line,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0)] using hz
  apply change (plus (times (a*m^2) o)
    (plus (times (a*m) (h1 S H.first)) (times k (h2 S H.first))))
  · ring
  · push_cast
    ring
  · push_cast
    linear_combination -(b^2)*he
  · rw [H.cube]
    push_cast
    ring

theorem coordinate (H : Fabric S b f c u Q) (s t j : ℤ) :
    image M 0 0 (2*(s*c+4*t*u)) (6*j*f) := by
  have d := plus (times s H.availableC) (times t (realise_pair S H.paired))
  apply change (plus d (times j (realise_triple S H.shifts))) <;> ring

theorem build (H : Fabric S b f c u Q) (a m k s t j : ℤ)
    (hk : a*(1-m) = 2*k) :
    image M (a*m^2) (a*m*b) (a*b^2+2*(s*c+4*t*u)) (6*j*f) := by
  apply change (plus (begin_rank H a m k hk) (coordinate H s t (j-a*m*Q))) <;>
    push_cast <;> ring

end Kfour
