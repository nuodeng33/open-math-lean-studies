module

public import StructureCompetition.BinaryForms.ModeWeights

/-! Combine the two exact extreme weights with the interior cost in a single finite estimate. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

def extremeMass (d : ℕ) (A : ℕ → ℂ) (j : ℕ) :=
  if j=0 ∨ j=d then 2*‖A j‖^2 else 0

theorem FourierData.extreme (h : FourierData d P A) (hd : 0<d) :
    ∑ j∈Finset.range (d+1), extremeMass d A j=topAmplitude d P^2 := by
  have hs : (Finset.range (d+1)).filter (fun j => j=0 ∨ j=d)=({0,d} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [extremeMass_sum,hs,Finset.sum_pair hd.ne,h.amplitude]
  have hh := h.reflection 0 (Nat.zero_le d)
  rw [Nat.sub_zero] at hh
  rw [hh,Complex.norm_conj]
  ring
where
  extremeMass_sum : ∑ j∈Finset.range (d+1), extremeMass d A j =
      ∑ j∈(Finset.range (d+1)).filter (fun j => j=0 ∨ j=d), 2*‖A j‖^2 :=
    by simp only [extremeMass,Finset.sum_filter]

theorem weighted_cost (hd : 3≤d) (A : ℕ → ℂ) {j : ℕ} (hj : j∈Finset.range (d+1)) :
    2*tailCost d*(‖A j‖^2/(d.choose j:ℝ))-(tailCost d-1)*extremeMass d A j ≤
      ‖A j‖^2*(1+(mode d j/d)^2) := by
  unfold extremeMass
  split
  · rename_i h
    have hm : (mode d j/d)^2=1 := by
      rcases h with h|h
      · simp [h,mode,div_self (Nat.cast_ne_zero.mpr (show d≠0 by omega) : (d:ℝ)≠0)]
      rw [h,mode,show (d:ℝ)-2*d= -(d:ℝ) by ring,neg_div,
        div_self (by positivity : (d:ℝ)≠0),neg_sq,one_pow]
    have hc : d.choose j=1 := by rcases h with rfl|rfl <;> simp
    rw [hm,hc,Nat.cast_one,div_one]
    linarith only
  rename_i h
  rw [Finset.mem_range] at hj
  have h₁ := mode_weight hd (by omega : 0<j) (by omega : j<d)
  rw [mul_zero,sub_zero,←mul_div_assoc,div_le_iff₀ (weight_pos _ (Finset.mem_range.mpr hj))]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖A j‖)]

theorem FourierData.top_bound (h : FourierData d P A) (hd : 3≤d) (hf : Feasible d P) :
    tailCost d*(energy d P/2^(d-1)-topAmplitude d P^2)≤1-topAmplitude d P^2 := by
  have hh := (Finset.sum_le_sum (fun _ hj => weighted_cost hd A hj)).trans
    (h.integrated (by omega) hf)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,h.extreme (by omega),
    ←h.weighted] at hh
  have hv : energy d P/2^(d-1)=2*(energy d P/2^d) := by
    rw [show (2:ℝ)^d=2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]]
    field_simp
  rw [hv]
  linarith only [hh]

end
end StructureCompetition.BinaryForms
