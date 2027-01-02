module

public import LogRank.ReachCutBase

/-! Price of the prescribed accuracy and monotonicity of the common support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ReachCut

open Finset Real Matrix Jet Moment
open scoped Classical

variable {K e q r r₀ d p t g B a : ℕ}

theorem Ready.initial (h : Ready d e g K p) (r₀ : ℕ) : r₀ ≤ budgetRank r₀ K := by
  have hk := h.pos
  exact (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hk 12000)))

theorem Ready.loss_pos (h : Ready d e g K p) : 0 < loss K := by
  have hk := h.pos
  unfold loss
  positivity

theorem budget_cast (r₀ K : ℕ) :
    (budgetRank r₀ K:ℝ) = ((r₀:ℝ)+1)^2 * (K:ℝ)^12000 := by
  simp only [budgetRank,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

theorem accuracy (r₀ K : ℕ) :
    ((r₀:ℝ)/(loss K)^2)^2 ≤ (budgetRank r₀ K:ℝ) := by
  rw [loss,one_div,inv_pow,div_inv_eq_mul,mul_pow,← pow_mul,← pow_mul,
    show 3000*2*2=12000 by decide,budget_cast]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _) (by positivity)

theorem Ready.response (h : Ready d e g K p) :
    2/(K:ℝ)^1200 + loss K ≤ 3/(K:ℝ)^1200 := by
  have hl : 1 ≤ (K:ℝ) := by exact_mod_cast h.pos
  have hp := zero_lt_one.trans_le hl
  have hh : loss K ≤ 1/(K:ℝ)^1200 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ hl (by decide : 1200 ≤ 3000))
  exact (add_le_add_right hh _).trans_eq (by rw [← add_div]; norm_num)

theorem support_mono (H : Type) [Fintype H] {m n : ℕ} (hm : m ≤ n) :
    cutSupport H m ⊆ cutSupport H n := by
  intro j hj
  by_cases hn : n ≤ Fintype.card H
  · rw [cutSupport,dite_eq_left (hm.trans hn)] at hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    rw [cutSupport,dite_eq_left hn]
    exact mem_map.mpr ⟨Fin.castLE hm i,mem_univ _,rfl⟩
  rw [cutSupport,dite_eq_right hn]
  exact mem_univ _

theorem op_mono {H L : Type} [Fintype H] [Fintype L] {B : Matrix H L ℝ}
    {x y : ℝ} (hx : 0 ≤ x) (h : opLE B x) (hle : x ≤ y) :
    opLE B y := fun w => (h w).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hle _) (Angle.nn w))

end LogRank.ReachCut
