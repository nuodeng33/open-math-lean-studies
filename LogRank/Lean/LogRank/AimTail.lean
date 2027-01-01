module

public import LogRank.AimBase

/-! A regular list of left vectors controls the exceptional set for each right direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Aim

open Finset Real Matrix Jet Moment
open scoped Classical
variable {d e r t : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {U V : Finset Y} {v : Y → H → ℝ}

theorem base_room (h : Frost.Scale d e t) :
    MatchScale.Room d (e*(8*d)+2*d*(8*d)) t := by
  obtain ⟨b,hbt,hb⟩ := h
  exact Frost.raise_base hb ((Frost.power_ge hb).trans_eq hbt.symm)

theorem level_charge (h : Frost.Scale d e t) {x : ℝ}
    (hx : x ≤ ((t:ℝ)^(2*d+30))⁻¹) :
    2*((t:ℝ)^(4*d+16)*x)+2*(1+(t:ℝ)^(2*d+3)) ≤ (t:ℝ)^(2*d+4) := by
  have ht := (base_room h).real
  have hp : 0 < (t:ℝ) := by linarith only [ht]
  have he := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (t:ℝ)^(4*d+16))
  have heq : (t:ℝ)^(4*d+16) * ((t:ℝ)^(2*d+30))⁻¹ ≤ (t:ℝ)^(2*d+3) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by linarith only [ht]) (by omega)
  have h₁ : 1 ≤ (t:ℝ)^(2*d+3) := one_le_pow₀ (by linarith only [ht])
  rw [show 2*d+4 = 2*d+3+1 by omega, pow_succ' (t:ℝ) (2*d+3)]
  linarith only [he,heq,h₁,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (t:ℝ)^(2*d+3))]

theorem section_tail (hs : Frost.Scale d e t)
    (h : Regular ((t:ℝ)^(4*d+16)) v U) (hQ : Contractive Q) (hV : V ⊆ U)
    {w : L → ℝ} (hw : w ⬝ᵥ w = 1)
    (hp : avg U (fun i => test Q (tens (v i) w)) ≤ ((t:ℝ)^(2*d+30))⁻¹) :
    (∑ i : V, if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) w) then (1:ℝ) else 0) ≤
      U.card * exp (-(t:ℝ)^(2*d+3)) := by
  have ht := hs.pos
  have hk : 0 < (t:ℝ)^(4*d+16) := by positivity
  have hc : Controlled ((t:ℝ)^(4*d+16)) U (fun i => test Q (tens (v i) w)) := by
    simp_rw [section_test]
    exact h.controlled hk (hQ.sectionAt hw)
  have hd := hc.tail h.1 _ (level_charge hs hp)
  have he : (t:ℝ)^(4*d+16) * (1/(t:ℝ)^(2*d+12)) = (t:ℝ)^(2*d+4) := by
    rw [mul_one_div, show 4*d+16 = 2*d+4+(2*d+12) by omega, pow_add, mul_div_cancel_right₀ _ (by positivity)]
  rw [← he] at hd
  simp only [mul_lt_mul_iff_right₀ hk] at hd
  have hu := mul_le_mul_of_nonneg_left hd (card_real h.1).le
  rw [avg_times h.1] at hu
  rw [sum_coe_sort V (fun i => if 1/(t:ℝ)^(2*d+12) < test Q (tens (v i) w) then (1:ℝ) else 0)]
  apply le_trans _ hu
  exact sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => by split <;> norm_num)

end LogRank.Aim
