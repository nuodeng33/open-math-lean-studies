module

public import StructureCompetition.SevenMarks.SquareTests

/-!
# Exact real recovery at a positive first row

SEVEN-MARK-BOUND-CHECK.md §§1–2. A single value of AB determines
the other three input rows. There is no assumption on u or v.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {s : Axes} {r : Six} {m : ℝ}

def recover (r : Six) (m : ℝ) : Quad :=
  ⟨√(r 0),m/√(r 0),r 1/(2*√(r 0)),r 2/(2*√(r 0))⟩

theorem doubleD (h : s.2.2 ≠ 0) (r : Six) :
    2*s.2.2*D s r = r 1*r 2-2*r 0*r 5 := by
  rw [D,mul_inv_cancel_left₀ (by positivity)]

theorem real_square (h : s.2.2 ≠ 0) (hp : 0 < r 0)
    (hd : D s r = m^2) (hf : left s r = r 1*m) (hg : right s r = r 2*m) :
    r = Q s (recover r m) := by
  have ha := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  have ht := doubleD h r
  rw [left,hd] at hf
  rw [right,hd] at hg
  rw [hd] at ht
  rw [six_Q]
  funext i
  fin_cases i <;> simp [recover] <;> field_simp
  all_goals rw [he]
  all_goals linarith only [hf,hg,ht]

theorem recover_left (h : s.2.2 ≠ 0) (hp : 0 < r 0) (ha : r 1 ≠ 0)
    (ht : Ra s r = 0) (hc : C₆ s r = 0) : r = Q s (recover r (left s r/r 1)) := by
  apply real_square h hp
  · rw [div_pow,eq_div_iff (pow_ne_zero 2 ha)]
    unfold Ra at ht
    linarith only [ht]
  · rw [mul_div_cancel₀ _ ha]
  rw [← mul_div_assoc,eq_div_iff ha]
  unfold C₆ at hc
  linarith only [hc]

theorem recover_right (h : s.2.2 ≠ 0) (hp : 0 < r 0) (hb : r 2 ≠ 0)
    (ht : Rb s r = 0) (hc : C₆ s r = 0) : r = Q s (recover r (right s r/r 2)) := by
  apply real_square h hp
  · rw [div_pow,eq_div_iff (pow_ne_zero 2 hb)]
    unfold Rb at ht
    linarith only [ht]
  · rw [← mul_div_assoc,eq_div_iff hb]
    unfold C₆ at hc
    linarith only [hc]
  rw [mul_div_cancel₀ _ hb]

end
end StructureCompetition.SevenMarks
