module

public import LogRank.CanopySmall

/-! The same inverse-rank power controls the squared response and the exceptional fraction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

def SmallProducts (q r : ℕ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {J Z : Type} [Fintype J] [Fintype Z] (Q : Matrix Z (Deck H J q) ℝ), Contractive Q →
    Angle.mass Q ≤ ((r:ℝ)+1)^2 →
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ U.card * (1 / ((r:ℝ)+1)^2000) ∧
      ∀ i : ℕ → X, Uses V q i → ∀ v : J → ℝ, en v ≤ 1 →
        test Q (branch x i v q) ≤ 1/((r:ℝ)+1)^2000

theorem exceptional (hk : 2^256 ≤ K) (hr : r+1 ≤ K^q) (hq : q ≤ K) :
    exp (-(K:ℝ)^5999) ≤ 1/((r:ℝ)+1)^2000 := by
  have hp : 2000 ≤ (K:ℝ) :=
    by exact_mod_cast (le_trans (by decide : 2000 ≤ (2:ℕ)^256) hk)
  have hp₀ : 0 < (K:ℝ) := by linarith
  have he := Real.log_le_log (by positivity) (show (r:ℝ)+1 ≤ (K:ℝ)^q by exact_mod_cast hr)
  rw [log_pow] at he
  have hl : log ((r:ℝ)+1) ≤ (K:ℝ)^2 := by
    rw [sq]
    exact he.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hp₀).trans (sub_le_self _ zero_le_one))
      (Nat.cast_nonneg q) |>.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hp₀.le))
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (FacetFlow.boost
    (by linarith) (by exact_mod_cast hp) (by decide))

theorem Tested.improve (hK : e ≤ K) (hk : 2^256 ≤ K) (hr : r+1 ≤ K^q)
    (he : 2403 * q ≤ e) (h : Tested K 8 e q U x) : SmallProducts q r U x := by
  intro J Z _ _ Q hQ hm
  have hp : Angle.mass Q ≤ (K:ℝ)^(q*2) := by
    rw [pow_mul]
    exact hm.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _)
  have hd : q+q*2+2400*q ≤ e := by
    rw [show q+q*2+2400*q = 2403*q by ring]
    exact he
  obtain ⟨V,hv,hc,hv'⟩ := h hd Q hQ hp
  have hq : q ≤ K := by
    have h0 : q ≤ e := (Nat.le_mul_of_pos_left q (by decide : 0 < 2403)).trans he
    exact h0.trans hK
  refine ⟨V,hv,hc.trans (mul_le_mul_of_nonneg_left (exceptional hk hr hq)
    (Nat.cast_nonneg _)),fun i hi v hv => test_small hk hr hm (hv' i hi v hv)⟩

end LogRank.Canopy
