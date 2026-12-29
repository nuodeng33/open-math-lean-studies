module

public import LogRank.BlendLog
public import LogRank.BlendRoundUp

/-! The common resolution dominates the product of the rank reserve and the activation threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


open Real
variable {M F J : ℝ}

theorem reserve (hm : 1 ≤ M) (hj : 1 ≤ J) (hs : J ≤ M^2) :
    log ((2:ℝ)^(64*(2*steps M J+4))) ≤ 512*M := by
  have ht := step_bound hm (zero_le_one.trans hj) hs
  rw [log_pow]
  apply le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) small_log)
  push_cast
  linarith

theorem enough (hm : 1 ≤ M) (hj : 1 ≤ J) (hf : 1 ≤ F) (hs : J ≤ M^2)
    (ht : F*logWeight F ≤ M^2) (hv : 0 < v)
    (hl : 896*M ≤ log ((v:ℝ)^steps M F)) :
    Room (steps M J) (steps M F) v (v^steps M F) := by
  have hb : 2^(64*(2*steps M J+4)) * threshold (steps M F)^steps M F ≤ v^steps M F := by
    suffices h : (2:ℝ)^(64*(2*steps M J+4)) *
        (threshold (steps M F):ℝ)^steps M F ≤ (v:ℝ)^steps M F by exact_mod_cast h
    have hp : 0 < threshold (steps M F) := by unfold threshold;positivity
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity)]
    linarith only [reserve hm hj hs,threshold_bill hm hf ht,hl,hm]
  refine ⟨steps_pos _ _,?_,rfl,?_,?_⟩
  · by_contra! hh
    have ha := Nat.pow_lt_pow_left hh (Nat.ne_of_gt (steps_pos M F))
    exact ha.not_ge (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hb)
  · exact (Nat.le_mul_of_pos_right _ (by unfold threshold;positivity)).trans hb
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show steps M J ≤ 64*(2*steps M J+4) by omega))).trans hb

theorem below (hm : 1 ≤ M) (hb : 0 < b)
    (hl : 896*M ≤ log (b:ℝ)) {x : ℝ} (hx : 0 < x) :
    x ≤ (b:ℝ)^steps M (1+log x) := by
  apply (log_le_log_iff hx (by positivity)).mp
  rw [log_pow]
  have h₁ := lower (zero_lt_one.trans_le hm) (1+log x)
  have h₂ := mul_le_mul_of_nonneg_left (by linarith only [hm,hl] : M ≤ log (b:ℝ))
    (Nat.cast_nonneg (α := ℝ) (steps M (1+log x)))
  exact (le_add_of_nonneg_left zero_le_one).trans (h₁.trans h₂)

end LogRank.Blend
