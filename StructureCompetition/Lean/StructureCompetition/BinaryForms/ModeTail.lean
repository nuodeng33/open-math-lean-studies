module

public import StructureCompetition.BinaryForms.ChooseScale

/-! Beyond the floor of one third of the log loss the real energy contribution is less than one quarter. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ} {q : ℝ}

def lossIndex (q : ℝ) := ⌊q/3⌋₊+1

theorem index_range (hq : 12<q) (hd : q≤d/20) :
    q/3<(lossIndex q:ℝ) ∧ 48*(lossIndex q:ℝ)≤d := by
  rw [lossIndex,Nat.cast_add,Nat.cast_one]
  have hp : 0<q := by linarith only [hq]
  exact ⟨Nat.lt_floor_add_one _,by linarith only [hq,hd,Nat.floor_le (show 0≤q/3 by positivity)]⟩

theorem tail_weight (hq : 12<q) (hd : q≤d/20) :
    2/(d.choose (lossIndex q):ℝ)<exp (-q)/4 := by
  obtain ⟨hl,hr⟩ := index_range hq hd
  have hc := choose_geometric (by norm_num : (1:ℝ)≤48) hr
  have he : exp (q+log 8)<(48:ℝ)^lossIndex q := by
    rw [←Real.exp_log (by positivity : 0<(48:ℝ)^lossIndex q),Real.log_pow,Real.exp_lt_exp,
      show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    push_cast
    linarith only [hl,hq,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left log_forty_eight.le
        (Nat.cast_nonneg (lossIndex q) : 0≤(lossIndex q:ℝ))]
  have hh := he.trans_le hc
  rw [Real.exp_add,Real.exp_log (by norm_num)] at hh
  have hp : (0:ℝ)<d.choose (lossIndex q) := lt_trans (by positivity) hh
  rw [Real.exp_neg,←one_div,div_div,div_lt_div_iff₀ hp (by positivity)]
  linarith only [hh]

theorem FourierData.tail_bound (h : FourierData d P A) (hd : 0<d) (hb : Balanced d P)
    (hq : 12<logLoss d P) (hl : logLoss d P≤d/20) :
    ∑ j∈Finset.range (d/2+1) \ Finset.range (lossIndex (logLoss d P)), share d A j <
      relativeEnergy d P/4 := by
  let k := lossIndex (logLoss d P)
  let U := Finset.range (d/2+1)
  let V := U \ Finset.range k
  have hm : k≤d := by
    have hh : 48*k≤d := by exact_mod_cast (index_range hq hl).2
    omega
  have hp : (0:ℝ)<d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have ht (j) (hj : j∈V) : share d A j≤powerAt d A j/(d.choose k:ℝ) := by
    obtain ⟨ha,hb'⟩ := Finset.mem_sdiff.mp hj
    rw [show U=_ from rfl,Finset.mem_range] at ha
    rw [Finset.mem_range] at hb'
    exact div_le_div_of_nonneg_left (power_nonnegative ..) hp
      (Nat.cast_le.mpr (choose_rises (by omega) (by omega)))
  have hv := Finset.sum_le_sum ht
  rw [←Finset.sum_div] at hv
  have he := (Finset.sum_le_sum_of_subset_of_nonneg (show V⊆U from Finset.sdiff_subset)
    (fun i _ _ => power_nonnegative d A i)).trans
    (h.total_power hd (supporting_iff.mpr hb).2.1.le)
  have hh := tail_weight hq hl
  rw [logLoss,neg_neg,Real.exp_log (relative_positive hb)] at hh
  exact (hv.trans (div_le_div_of_nonneg_right he hp.le)).trans_lt hh

end
end StructureCompetition.BinaryForms
