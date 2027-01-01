module

public import LogRank.CanopyFreeObserved

/-! Restore both discarded spectra at a cost below one tenth of the middle allowance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {U : Finset Y} {x : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B P D : Matrix L L ℝ}

variable {W : Angle.Functions H} {V : Angle.Functions Z}
    {F : Angle.Frame W} {G : Angle.Frame V}

theorem extra_price (hK : 2^256 ≤ K) :
    1/(K:ℝ)^2401 ≤ (1/1000) * (1/(K:ℝ)^2400) := by
  rw [pow_succ']
  have hh := PaneFlow.big hK
  have hk : 0 < (K:ℝ) := by linarith only [hh]
  field_simp
  linarith only [hh]

theorem restore (hK : 2^256 ≤ K)
    (hF : ∀ w, test (leftShape Q)ᵀ (w - F.op *ᵥ w) ≤ (1/(K:ℝ)^2401) * en w)
    (hG : ∀ w, test Qᵀ (w - G.op *ᵥ w) ≤ (1/(K:ℝ)^2401) * en w)
    {u : H → ℝ} (hu : u ⬝ᵥ u ≤ 1) (v : L → ℝ)
    (hm : test (reduce F G Q) (tens (F.Bᵀ *ᵥ u) v) ≤ 1/(K:ℝ)^2400 * en v) :
    test Q (tens u v) ≤ 11/10 * (1/(K:ℝ)^2400 * en v) := by
  let u₁ := F.op *ᵥ u
  have h₁ : test Q (tens u₁ v) ≤ 1/(K:ℝ)^2400 * en v + 1/(K:ℝ)^2401 * en v := by
    rw [reduce_test] at hm
    apply (projected (by positivity) hG _).trans
    refine add_le_add hm (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Square.en_pair]
    exact mul_le_of_le_one_left (en_nn _) ((dim_frame_short F _).trans hu)
  have h₂ : test Q (tens (u-u₁) v) ≤ 1/(K:ℝ)^2401 * en v :=
    (left_control Q _ _).trans (mul_le_mul_of_nonneg_right
      ((hF u).trans (mul_le_of_le_one_right (by positivity) hu)) (en_nn _))
  have hx := weighted_add (Q *ᵥ tens u₁ v) (Q *ᵥ tens (u-u₁) v)
    (by norm_num : (0:ℝ) < 1/20) (by norm_num : (1/20:ℝ) * 20 = 1)
  have ht : tens u₁ v + tens (u-u₁) v = tens u v := by
    funext i
    simp only [tens,Pi.add_apply,Pi.sub_apply]
    ring
  rw [← mulVec_add,ht] at hx
  apply hx.trans
  change (1+1/20:ℝ) * test Q (tens u₁ v) + (1+20)*test Q (tens (u-u₁) v) ≤ _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (extra_price hK) (en_nn v),
    mul_nonneg (show 0 ≤ 1/(K:ℝ)^2400 by positivity) (en_nn v)]

end LogRank.CanopyFree
