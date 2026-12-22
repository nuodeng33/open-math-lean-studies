module

public import StructureCompetition.BinaryForms.TopExclusion

/-! Collect conjugate mode pairs and retain the central term once in even degree. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

def pairedTerm (d : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  if 2*j<d then 2*f j else if 2*j=d then f j else 0

theorem paired_sum (d : ℕ) (f : ℕ → ℝ) (hf : ∀ j≤d, f (d-j)=f j) :
    ∑ j∈Finset.range (d/2+1), pairedTerm d f j = ∑ j∈Finset.range (d+1), f j := by
  have he (j) (hj : j∈Finset.range (d+1)) :
      pairedTerm d f j+pairedTerm d f (d-j)=2*f j := by
    rw [Finset.mem_range,Nat.lt_succ_iff] at hj
    rw [pairedTerm,pairedTerm,hf j hj]
    split_ifs <;> first | omega | ring
  have hr := Finset.sum_range_reflect (pairedTerm d f) (d+1)
  rw [Nat.succ_sub_one] at hr
  have hh := Finset.sum_congr rfl he
  rw [Finset.sum_add_distrib,hr,←Finset.mul_sum] at hh
  have ht : ∑ j∈Finset.range (d+1), pairedTerm d f j=∑ j∈Finset.range (d+1), f j :=
    by linarith only [hh]
  refine Eq.trans ?_ ht
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j _ h
  rw [Finset.mem_range] at h
  rw [pairedTerm,ite_eq_right (by omega : ¬2*j<d),ite_eq_right (by omega : 2*j≠d)]

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

def amplitudeAt (d : ℕ) (A : ℕ → ℂ) (j : ℕ) :=
  if 2*j=d then (A j).re else 2*‖A j‖

def phaseAt (d : ℕ) (A : ℕ → ℂ) (j : ℕ) :=
  if 2*j=d then 0 else (A j).arg

def powerAt (d : ℕ) (A : ℕ → ℂ) (j : ℕ) :=
  (if 2*j=d then (2:ℝ) else 1)*amplitudeAt d A j^2

theorem FourierData.constant_term (h : FourierData d P A) (he : 2*j=d) :
    (A j).im=0 ∧ ‖A j‖^2=(A j).re^2 := by
  have hi := h.reflection j (by omega)
  rw [show d-j=j by omega] at hi
  have hv := congrArg Complex.im hi
  rw [Complex.conj_im] at hv
  have hn : (A j).im=0 := by linarith only [hv]
  exact ⟨hn,by rw [Complex.sq_norm,Complex.normSq_apply,hn,zero_mul,add_zero,sq]⟩

end
end StructureCompetition.BinaryForms
