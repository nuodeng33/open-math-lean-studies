import ParityBills

/-! The exact energy coefficient in (8) can be sandwiched one step
    at a time, then telescoped. No infinite product of ratio errors. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Real Filter
open scoped Topology
variable {η q₀ ρ d : ℝ} {Y : ℕ → State} {U : Hidden}

def D (t : ℝ) := (1+t)*(3-t)/(1-t^2)

theorem D_eq (hl : 0 ≤ q₀) (hh : q₀ < 1) : D q₀ = (3-q₀)/(1-q₀) := by
  rw [D,show 1-q₀^2 = (1+q₀)*(1-q₀) by ring]
  exact mul_div_mul_left _ _ (by positivity)

theorem D_ge (hl : 0 ≤ q₀) (hh : q₀ < 1) : 1 ≤ D q₀ := by
  rw [D_eq hl hh,le_div_iff₀ (sub_pos.mpr hh)]
  linarith

theorem one_coeff (hd : 0 < d) (hd' : d ≤ 1)
    (hl : 1/10^9 ≤ q₀) (hh : q₀ ≤ 1-2/10^9)
    (hn : 0 ≤ ρ) (hc : |ρ-q₀| ≤ d/10^20) :
    ρ ≤ (1+d)*q₀ ∧
    (1-d)*D q₀*(1-ρ^2) + d/10^10 ≤ (1+ρ)*(3-ρ) ∧
    (1+ρ)*(3-ρ) ≤ (1+d)*D q₀*(1-ρ^2) := by
  have hr : ρ ≤ 1-1/10^9 := by linarith [(abs_le.mp hc).2]
  have hp : 0 ≤ q₀ := by linarith
  have ht : q₀ < 1 := by linarith
  have h0 : 0 < 1-q₀ := sub_pos.mpr ht
  have hb : 1/10^9 ≤ 1-ρ^2 := by
    linarith [mul_le_mul_of_nonneg_left (show ρ ≤ 1 by linarith) hn]
  have he : ((1+ρ)*(3-ρ)-D q₀*(1-ρ^2))*(1-q₀) = 2*(1+ρ)*(ρ-q₀) := by
    rw [D_eq hp ht]
    field_simp
    <;> ring
  have he' : |(1+ρ)*(3-ρ)-D q₀*(1-ρ^2)| ≤ d/10^10 := by
    apply le_of_mul_le_mul_right _ h0
    rw [← abs_of_pos h0,←abs_mul, he, abs_mul,abs_of_pos (by positivity : 0 < 2*(1+ρ)),abs_of_pos h0]
    have hj := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(1+ρ))
    linarith [mul_le_mul_of_nonneg_right hr hd.le,mul_le_mul_of_nonneg_right hh hd.le]
  have hx := mul_le_mul_of_nonneg_left
    (hb.trans (le_mul_of_one_le_left (by linarith) (D_ge hp ht))) hd.le
  exact ⟨by linarith [(abs_le.mp hc).2,mul_le_mul_of_nonneg_left hl hd.le],
      by linarith [(abs_le.mp he').1], by linarith [(abs_le.mp he').2]⟩

def ratio (Y : ℕ → State) (i : ℕ) := |a (Y (i+1))|/|a (Y i)|

theorem ratio_signed (hy : ToEnd η Y U) (hf : EveryFlip Y) (i : ℕ) :
    a (Y (i+1)) = - ratio Y i * a (Y i) := by
  have hz := hy.2.1 i
  unfold ratio
  rcases lt_or_gt_of_ne hz with h|h
  · rw [abs_of_neg h,abs_of_pos ((hf i).mpr h.not_gt),div_neg,neg_neg,div_mul_cancel₀ _ hz]
  · rw [abs_of_pos h,abs_of_nonpos (le_of_not_gt (fun hv => (hf i).mp hv h)),neg_div,
      neg_neg,div_mul_cancel₀ _ hz]

theorem energy_drop (hy : ToEnd η Y U) (hf : EveryFlip Y) (i : ℕ) :
    energy (unpack (Y i)) - energy (unpack (Y (i+1))) =
      (1+ratio Y i)*(3-ratio Y i)*a (Y i)^2 - size (u (Y (i+1))-u (Y i)) := by
  have hc := cancellation η (Y i)
  rw [←hy.1 i,ratio_signed hy hf i] at hc
  rw [energy_row,energy_row,ratio_signed hy hf i]
  simp only [size,Prod.fst_sub,Prod.snd_sub]
  linear_combination -2 * hc

end MAIS.CoinLine.Parity
