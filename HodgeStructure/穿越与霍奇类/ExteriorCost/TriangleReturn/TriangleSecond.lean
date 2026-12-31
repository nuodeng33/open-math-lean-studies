import TriangleBounds

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] [DecidableEq I]
  {c u : I → ℝ} {d : I → I → ℝ} {E : Cube I} {b U D W a r : ℝ}

theorem Names.second (h : Names c u d E b U D W) (ha : 0 ≤ a)
    (hz : graph (column (adjoin (-a) c) (resid r u d E)) (some none)=0) :
    (4*a^2+r^2+4*U^2+D^2)*|r| ≤ D*(2*a*b+2*b^2+5*U^2+2*D^2+W^2+2*U*W) := by
  rw [graphSecond,h.vu,h.md] at hz
  rw [← abs_of_nonneg (show 0 ≤ 4*a^2+r^2+4*U^2+D^2 by positivity),← abs_mul]
  obtain ⟨h1,h2⟩ := abs_le.mp h.diag
  obtain ⟨h3,h4⟩ := abs_le.mp h.quad
  obtain ⟨h5,h6⟩ := abs_le.mp h.vec
  obtain ⟨h7,h8⟩ := abs_le.mp h.mix
  obtain ⟨h9,h10⟩ := abs_le.mp h.cube
  obtain ⟨h11,h12⟩ := abs_le.mp h.total
  have h13 := mul_le_mul_of_nonneg_left h1 ha
  have h14 := mul_le_mul_of_nonneg_left h2 ha
  apply abs_le.mpr
  constructor <;> linarith

omit [Fintype I] [DecidableEq I] in
theorem clash (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) (hd : 0 ≤ D)
    (hgt : 3*D^2+2*W^2 < r^2)
    (hz : (4*a^2+r^2+4*U^2+D^2)*|r| ≤ D*(2*a*b+2*b^2+5*U^2+2*D^2+W^2+2*U*W)) :
    False := by
  have hr : 3*D/2 < |r| := by
    by_contra! h
    have ht := mul_self_le_mul_self (abs_nonneg _) h
    rw [←pow_two,sq_abs] at ht
    nlinarith [sq_nonneg D, sq_nonneg W]
  have hp : 0 < 4*a^2+r^2+4*U^2+D^2 := by
    nlinarith [sq_nonneg a,sq_nonneg U,sq_nonneg D,sq_nonneg W]
  have h0 := mul_lt_mul_of_pos_left hr hp
  have h1 : 2*a*b+2*b^2+5*U^2+2*D^2+W^2+2*U*W ≤
      (3/2)*(4*a^2+r^2+4*U^2+D^2) := by
    nlinarith [sq_nonneg D,sq_nonneg W,sq_nonneg (U-W)]
  have ht := mul_le_mul_of_nonneg_left h1 hd
  linarith

theorem Names.secondBound (h : Names c u d E b U D W) (ha : 0 ≤ a)
    (hba : b ≤ a)
    (hz : graph (column (adjoin (-a) c) (resid r u d E)) (some none)=0) :
    r^2 ≤ 3*D^2+2*W^2 :=
  le_of_not_gt fun hgt => clash ha h.hb hba h.hd hgt (h.second ha hz)

end TriangleReturn
