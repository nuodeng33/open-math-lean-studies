module

public import StructureCompetition.BinaryForms.ModeAllowance

/-! The real mode powers sum to at most two and the normalized energy shares are controlled by their amplitudes. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

theorem power_real (d : ℕ) (A : ℕ → ℂ) (j : ℕ) :
    powerAt d A j=modeFactor d j*realAmplitude d A j^2 := by
  rw [realAmplitude,sq_abs]
  rfl

theorem factor_one (d j : ℕ) : 1≤modeFactor d j := by
  unfold modeFactor
  split <;> norm_num

theorem power_nonnegative (d : ℕ) (A : ℕ → ℂ) (j : ℕ) : 0≤powerAt d A j := by
  rw [power_real]
  exact mul_nonneg (zero_le_one.trans (factor_one ..)) (sq_nonneg _)

theorem FourierData.total_power (h : FourierData d P A) (hd : 0<d) (hf : Feasible d P) :
    ∑ j∈Finset.range (d/2+1), powerAt d A j≤2 := by
  have he := h.integrated_real hd hf
  have hh := Finset.sum_le_sum (s := Finset.range (d/2+1))
    (f := fun j => powerAt d A j/2)
    (g := fun j => powerAt d A j*(1+(mode d j/d)^2)/2)
    (fun j _ => by
      linarith only [mul_nonneg (power_nonnegative d A j) (sq_nonneg (mode d j/d))])
  rw [←Finset.sum_div] at hh
  linarith only [hh,he]

theorem FourierData.power_bound (h : FourierData d P A) (hd : 0<d) (hf : Feasible d P)
    (hj : j∈Finset.range (d/2+1)) : powerAt d A j≤2 :=
  (Finset.single_le_sum (fun i _ => power_nonnegative d A i) hj).trans (h.total_power hd hf)

theorem FourierData.amplitude_bound (h : FourierData d P A) (hd : 0<d) (hf : Feasible d P)
    (hj : j∈Finset.range (d/2+1)) : realAmplitude d A j≤2 := by
  have he := h.power_bound hd hf hj
  rw [power_real] at he
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [he,mul_le_mul_of_nonneg_right (factor_one d j) (sq_nonneg (realAmplitude d A j))]

theorem FourierData.share_le (h : FourierData d P A) (hd : 0<d) (hb : Balanced d P)
    (hj : j≤d) : share d A j≤relativeEnergy d P*realAmplitude d A j := by
  have hp : (0:ℝ)<d.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [share,div_le_iff₀ hp,power_real]
  linarith only [mul_le_mul_of_nonneg_right (h.allowance hd hb hj)
    (show 0≤realAmplitude d A j from abs_nonneg _)]

theorem FourierData.raw_le (h : FourierData d P A) (hd : 0<d) (hb : Balanced d P)
    (hj : j≤d) : realAmplitude d A j≤relativeEnergy d P*d.choose j := by
  have hh := mul_le_mul_of_nonneg_right (factor_one d j)
    (show 0≤realAmplitude d A j from abs_nonneg _)
  rw [one_mul] at hh
  exact hh.trans (h.allowance hd hb hj)

theorem relative_positive (h : Balanced d P) : 0<relativeEnergy d P := by
  obtain ⟨_,_,hh⟩ := h
  exact div_pos (energy_pos hh.form hh.nonzero) (by positivity)

end
end StructureCompetition.BinaryForms
