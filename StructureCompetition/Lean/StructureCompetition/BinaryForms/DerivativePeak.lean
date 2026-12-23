module

public import StructureCompetition.BinaryForms.RelativeEnergy

/-! More than half of the directions active forces a full arc and hence a large real derivative, with a lower bound on the leading harmonic. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem CriticalFrame.large_derivative (h : CriticalFrame d P b S)
    (hc : d<2*(contacts d P).ncard) :
    ∃ t, 2/π≤|traceForm d (rotor d P) t| := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  have hm := h.missing
  unfold lostDirections at hm
  have hp : 0<(fullArcs d P b S).card := by omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
  obtain ⟨t,_,he⟩ := (h.arc hu).sample
  have hg := (arc_mem.mp hu).1
  have hh : u.2-u.1≤π := by linarith only [(h.bounds _ hg.left).1,(h.bounds _ hg.right).2]
  exact ⟨t,(div_le_iff₀ pi_pos).mpr (he.symm.trans_le
    (mul_le_mul_of_nonneg_left hh (abs_nonneg _)))⟩

theorem CriticalFrame.amplitude_lower (h : CriticalFrame d P b S)
    (hc : d<2*(contacts d P).ncard) : 1/((d:ℝ)*2^d)≤topAmplitude d P := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  obtain ⟨t,ht⟩ := h.large_derivative hc
  rw [h.product] at ht
  have hh := Finset.prod_le_prod₀ (s := S) (f := fun x => 2*|sin (t-x)|) (g := fun _ => 2)
    (fun _ _ => by positivity) (fun x _ => by linarith only [abs_sin_le_one (t-x)])
  rw [Finset.prod_const,h.size] at hh
  have hv := ht.trans (mul_le_mul_of_nonneg_left hh
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h.top_positive.le) (by norm_num)))
  have hl : (1:ℝ)/2≤2/π := (div_le_div_iff₀ (by norm_num) pi_pos).mpr
    (by linarith only [pi_lt_four])
  rw [div_le_iff₀ (by positivity)]
  linarith only [hv,hl]

def topRate (d : ℕ) (P : ℝ[X]) := -log (topAmplitude d P)/d
def energyRate (d : ℕ) (P : ℝ[X]) := -log (relativeEnergy d P)/d

theorem CriticalFrame.rates (h : CriticalFrame d P b S) (hb : Balanced d P)
    (hc : d<2*(contacts d P).ncard) :
    energyRate d P≤topRate d P ∧ topRate d P≤log 2+log d/d ∧
      energyRate d P≤log 2 := by
  have hd : 0<d := h.size ▸ Finset.card_pos.mpr ⟨_,h.end_mem⟩
  have ht : topAmplitude d P≤relativeEnergy d P := hb.top_test
  have he := Real.log_le_log h.top_positive ht
  refine ⟨div_le_div_of_nonneg_right (neg_le_neg he) (Nat.cast_nonneg _),?_,?_⟩
  · have hl := Real.log_le_log (by positivity) (h.amplitude_lower hc)
    rw [one_div,Real.log_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
    rw [topRate,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [hl]
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<1) hb.energy_one
  rw [Real.log_one] at hl
  have hp : 0<energy d P := zero_lt_one.trans_le hb.energy_one
  rw [energyRate,relativeEnergy,Real.log_div hp.ne' (by positivity),Real.log_pow,
    div_le_iff₀ (by positivity),Nat.cast_sub hd,Nat.cast_one]
  linarith only [hl,Real.log_pos (by norm_num : (1:ℝ)<2)]

end
end StructureCompetition.BinaryForms
