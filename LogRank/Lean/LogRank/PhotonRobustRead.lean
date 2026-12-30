module

public import LogRank.PhotonRobustSignal
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A fixed linear response whose output on each input has norm at most
two. The success criterion is a signed correlation in each branch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix Real StatePick
open scoped Classical

variable {X I J : Type} [Fintype I] [Fintype J] {S T : Finset X} {a κ p : ℝ}

private theorem robust_constant (ha : 16 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    κ^2 * p * (1-p) * log a / (4*a) ≤
      κ^2 * p * (1-p) / (a/2) * (log (1/(4/a)) - 1) := by
  have ha' : 0 < a := by linarith
  have ht : log a / 8 ≤ log (1/(4/a)) - 1 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 16) ha
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow] at h
    rw [one_div, inv_div, log_div ha'.ne' (by norm_num), show (4:ℝ) = 2^2 by norm_num,
      log_pow]
    norm_num at h ⊢
    linarith only [h, log_two_gt_d9]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht
    (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hp) (sub_nonneg.mpr hp'))
      (by positivity)))
  exact le_of_eq (by ring)

theorem robust_read (z : X → I → ℝ) (u : X → J → ℝ) (L : Matrix J I ℝ)
    (ha : 16 ≤ a) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ v, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (hb : ∀ i ∈ T, (L *ᵥ z i) ⬝ᵥ (L *ᵥ z i) ≤ 4)
    (hsub : S ⊆ T) (hs : S.Nonempty) (hd : (T \ S).Nonempty)
    (hlow : ∀ i ∈ S, κ ≤ u i ⬝ᵥ L *ᵥ z i)
    (hhigh : ∀ i ∈ T \ S, u i ⬝ᵥ L *ᵥ z i ≤ -κ) :
    let p := (S.card:ℝ) / T.card
    κ^2 * p * (1-p) * log a / (4*a) ≤ p*(view (signal z u) S).val +
      (1-p)*(view (signal z u) (T \ S)).val - (view (signal z u) T).val := by
  intro p
  have ha' : 0 < a := by linarith
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hp' : p ≤ 1 := by
    apply (div_le_one (StatePick.card_pos (hs.mono hsub))).mpr
    exact_mod_cast card_le_card hsub
  have hδ : κ^2 / (a/2) ≤ 4/a := by
    have h₀ : κ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hk.le hk' 2
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) ha'.le
  have hδ' : 4/a < 1 := (div_lt_one ha').mpr (by linarith)
  have hr (i : X) : (Lᵀ *ᵥ u i) ⬝ᵥ (Lᵀ *ᵥ u i) ≤ 2*(a/2) := by
    have he := Halo.bounded.transposed hl ha'.le (u i)
    rw [hu, mul_one] at he
    linarith only [he]
  apply le_trans (robust_constant ha hp hp')
  apply robust_mean z u L (by positivity) hk hδ hδ' hz hu hsub hs hd
  · simpa using sum_le_sum hlow
  · simpa using sum_le_sum hhigh
  · simpa using sum_le_sum (s := S) (fun i _ => hr i)
  · simpa using sum_le_sum (s := T \ S) (fun i _ => hr i)
  rw [show 2*(a/2*(4/a)) = 4 by field_simp]
  simpa using sum_le_sum hb

end LogRank.Photon
