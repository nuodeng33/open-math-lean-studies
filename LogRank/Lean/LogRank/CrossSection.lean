module

public import LogRank.CrossEstimate

/-! A fixed second direction can be tested on the same retained list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


theorem Regular.cross_section (h : Regular K (fun i => flat (A i)) U)
    (hK : 1 < K) (ht : 0 < t) (hQ : Contractive Q) (hS : Contractive Sᵀ)
    (hV : V ⊆ U) (P : ∀ i : V, Principal (A i * Sᵀ) t)
    {w : L → ℝ} (hw : w ⬝ᵥ w = 1)
    (hp : avg U (fun i => probe Q (A i) w) ≤ K⁻¹) (s : ℝ) :
    (∑ i : V, if 2*(s+2)/(K*t^2) < test Q (tens (P i).v w) then (1:ℝ) else 0) ≤
      U.card * exp (-s) := by
  have hk := zero_lt_one.trans hK
  have he : K * avg U (fun i => probe Q (A i) w) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hp hk.le).trans_eq (mul_inv_cancel₀ hk.ne')
  have hb := (h.probe_controlled hk hQ hw).tail h.1 s (z := 2*(s+2)) (by linarith only [he])
  let f (i : Y) := if 2*(s+2) < K * probe Q (A i) w then (1:ℝ) else 0
  change avg U f ≤ exp (-s) at hb
  have hu := mul_le_mul_of_nonneg_left hb (card_real h.1).le
  rw [avg_times h.1] at hu
  apply le_trans _ hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hV (fun i _ _ => by
    change 0 ≤ f i
    unfold f
    split <;> norm_num))
  rw [← sum_coe_sort V f]
  apply sum_le_sum
  intro i _
  unfold f
  split
  · rw [ite_eq_left (pair_large (P i) ht hk hS Q w s ‹_›)]
  split <;> norm_num

theorem Regular.cross_tail (h : Regular K (fun i => flat (A i)) U)
    (hK : 1 < K) (ht : 0 < t) (hQ : Contractive Q) (hS : Contractive Sᵀ)
    (hV : V ⊆ U) (hm : U.card ≤ 2 * V.card) (P : ∀ i : V, Principal (A i * Sᵀ) t)
    (hp : ∀ w : L → ℝ, w ⬝ᵥ w = 1 → avg U (fun i => probe Q (A i) w) ≤ K⁻¹)
    (s : ℝ) :
    (∑ i : V, ∑ j : V, if 2*(s+2)/(K*t^2) < test Q (tens (P i).v (P j).w)
      then (1:ℝ) else 0) ≤ 2 * exp (-s) * (V.card:ℝ)^2 := by
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := (univ : Finset V)) fun j _ =>
    h.cross_section hK ht hQ hS hV P (P j).unit (hp _ (P j).unit) s)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  calc
    _ ≤ (V.card:ℝ) * (2 * V.card * exp (-s)) := by
      have h₀ : (U.card : ℝ) ≤ 2 * V.card := by exact_mod_cast hm
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le)
        (Nat.cast_nonneg _)
    _ = _ := by ring

end LogRank.Moment
