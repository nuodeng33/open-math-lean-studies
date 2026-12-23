module

public import StructureCompetition.BinaryForms.ModeHead

/-! Summing the head and the tail excludes zero normalized exponential rate above the explicit degree threshold. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b : ℝ}

theorem CriticalFrame.head_sum (h : CriticalFrame d P b S) (ha : FourierData d P A)
    (hb : Balanced d P) (hd : 0<d) (hq : logLoss d P≤d/20) (hl : 12<logLoss d P) :
    ∑ j∈Finset.range (lossIndex (logLoss d P)), share d A j < relativeEnergy d P/2 := by
  let q := logLoss d P
  let k := lossIndex q
  have hk : 48*k≤d := by exact_mod_cast (index_range hl hq).2
  have hp : 0<q := by change 12<q at hl;linarith only [hl]
  have he (j) (hj : j∈Finset.range k) :
      share d A j≤relativeEnergy d P*((3/2)*exp (-3/5*q)*4^j) := by
    rw [Finset.mem_range] at hj
    have hv : (j:ℝ)≤q/3 := by
      have ht : j≤⌊q/3⌋₊ := Nat.le_of_lt_succ hj
      exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
    exact (ha.share_le hd hb (by omega : j≤d)).trans
      (mul_le_mul_of_nonneg_left (h.head_term ha hb hd hq hv) (relative_positive hb).le)
  have hm := Finset.sum_le_sum he
  rw [←Finset.mul_sum,←Finset.mul_sum] at hm
  obtain ⟨h₁,h₂⟩ := geometric_margin hl
  apply hm.trans_lt
  rw [show relativeEnergy d P/2=relativeEnergy d P*(1/2) by ring]
  exact mul_lt_mul_of_pos_left (h₁.trans_lt h₂) (relative_positive hb)

theorem CriticalFrame.exponential_loss (h : CriticalFrame d P b S) (hd : 10^6≤d)
    (hb : Balanced d P) (hn : ¬Harmonic d P) : d/20<logLoss d P := by
  have hd' : 0<d := by omega
  obtain ⟨A,ha⟩ := fourier_data hd' h.form
  by_contra! hq
  have hl := hb.loss_large hd hn
  have hh := h.head_sum ha hb hd' hq hl
  have ht := ha.tail_bound hd' hb hl hq
  have hk : 48*lossIndex (logLoss d P)≤d := by exact_mod_cast (index_range hl hq).2
  have hs := add_lt_add ht hh
  rw [Finset.sum_sdiff (Finset.range_mono (by omega : lossIndex (logLoss d P)≤d/2+1))] at hs
  have he : relativeEnergy d P=∑ j∈Finset.range (d/2+1), share d A j :=
    ha.energy_formula hd'
  linarith only [he,hs,relative_positive hb]

theorem CriticalFrame.positive_rate (h : CriticalFrame d P b S) (hd : 10^6≤d)
    (hb : Balanced d P) (hn : ¬Harmonic d P) : 1/20<energyRate d P := by
  rw [energyRate,lt_div_iff₀ (by positivity : 0<(d:ℝ))]
  have he := h.exponential_loss hd hb hn
  unfold logLoss at he
  linarith only [he]

end
end StructureCompetition.BinaryForms
