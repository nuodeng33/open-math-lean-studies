module

public import StructureCompetition.IsolatedGaps.Simple

/-! The variable-slope equation cannot hold near the distinguished normalized target. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set
open scoped Polynomial
noncomputable section

variable {u v w α μ ν r s β : ℝ} {Y : ℝ[X]}

lemma nominal_bound (ha : Signed α) (hm : Signed μ) (hs : 1 ≤ s) :
    |nominal u v w α μ s| ≤ s^2*(|u|+|v|+|w|) := by
  have hp : 0 < s := by linarith
  have ht := (abs_sub (u-α*s*v) (μ*s^2*w)).trans
    (add_le_add_left (abs_sub u (α*s*v)) _)
  have hh : |nominal u v w α μ s| ≤ |u| + s*|v| + s^2*|w| := by
    simpa only [nominal,abs_mul,ha.abs,hm.abs,abs_of_pos hp,abs_pow,one_mul] using ht
  apply hh.trans
  rw [mul_add,mul_add]
  have he : s ≤ s^2 := by nlinarith
  exact add_le_add (add_le_add (le_mul_of_one_le_left (abs_nonneg _) (hs.trans he))
    (mul_le_mul_of_nonneg_right he (abs_nonneg _))) le_rfl

lemma cost_of_move (h : Moves 1 Y) : 1 ≤ |Y.coeff 3| + |Y.coeff 4| + |Y.coeff 5| := by
  obtain ⟨α,μ,ν,r,s,ha,hm,hv,hr,hs,hb,he⟩ := h
  have hu : 1 ≤ s := by
    by_contra! hl
    have h₁ := pow_le_pow_left₀ hs.le hl.le 3
    rw [one_pow] at h₁
    rw [abs_one] at hb
    exact h₁.not_gt hb
  have hk := nominal_bound (u := Y.coeff 3) (v := Y.coeff 4) (w := Y.coeff 5) ha hm hu
  unfold FamilyEquation defect at he
  rw [sub_eq_zero.mp he,abs_mul,abs_mul,hv.abs,one_mul,abs_pow,abs_of_pos hs,abs_of_pos hr.pos] at hk
  have h₁ : s^2 ≤ r*s^53 := (pow_le_pow_right₀ hu (by decide : 2 ≤ 53)).trans
    (le_mul_of_one_le_left (by positivity) hr.lower)
  exact le_of_mul_le_mul_left (by rw [mul_one];exact h₁.trans hk) (sq_pos_of_pos hs)

lemma signed_product {a b : ℝ} (ha : Signed a) (hb : Signed b) : Signed (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Signed]

lemma slope_quotient {a ε : ℝ} (ha : a ≠ 0) (hw : ε*a = |a|) :
    ε/|a| = 1/a := by
  rw [div_eq_div_iff (abs_pos.mpr ha).ne' ha,hw,one_mul]

lemma power53_sign {a ε : ℝ} (he : Signed ε) (hw : ε*a = |a|) :
    |a|^53 = ε*a^53 := by
  rw [← hw,mul_pow]
  rcases he with rfl|rfl <;> norm_num

end

end StructureCompetition.IsolatedGaps
