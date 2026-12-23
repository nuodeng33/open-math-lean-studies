module

public import StructureCompetition.BinaryForms.CriticalExpense

/-! At small dominant frequency all but strictly fewer than d/280 of the critical directions lie near the perpendicular. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {S : Finset ℝ} {b t : ℝ}

def LightEnergy (d : ℕ) (P : ℝ[X]) := log (π*d*energy d P/2)≤26*d/100000

theorem CriticalFrame.concentrated (h : CriticalFrame d P b S) (hb : Balanced d P)
    (ht : 2/π≤|traceForm d (rotor d P) t|) (hl : LightEnergy d P) :
    280*(outsideAngles S t (π/8)).card<d := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  have he := h.expense hb ht (degree_angle (by norm_num : (2:ℝ)<8))
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤314/100) (by
    linarith only [pi_gt_d2] : (314:ℝ)/100≤π) 2
  have hh := mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (outsideAngles S t (π/8)).card : (0:ℝ)≤_)
  unfold LightEnergy at hl
  have hv : 280*((outsideAngles S t (π/8)).card:ℝ)<d := by
    linarith only [hh,hl,he,(Nat.cast_pos.mpr hd : 0<(d:ℝ))]
  exact_mod_cast hv

theorem Dominant.concentration (g : Dominant d A k) (ha : FourierData d P A)
    (h : CriticalFrame d P b S) (hd : 10^6≤d) (hb : Balanced d P)
    (hc : d<2*(contacts d P).ncard) (hl : relativeMode d k≤1/48) :
    ∃ t, 2/π≤|traceForm d (rotor d P) t| ∧ 280*(outsideAngles S t (π/8)).card<d := by
  obtain ⟨t,ht⟩ := h.large_derivative hc
  exact ⟨t,ht,h.concentrated hb ht (g.low_energy ha hd hb hl)⟩

theorem LightEnergy.energy (h : LightEnergy d P) (hd : 0<d) (hb : Balanced d P) :
    log (d*BinaryForms.energy d P)≤26*d/100000 := by
  have he := zero_lt_one.trans_le hb.energy_one
  apply le_trans _ h
  apply Real.log_le_log (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (show 2≤π by linarith only [pi_gt_three])
    (show 0≤d*BinaryForms.energy d P by positivity)]

end
end StructureCompetition.BinaryForms
