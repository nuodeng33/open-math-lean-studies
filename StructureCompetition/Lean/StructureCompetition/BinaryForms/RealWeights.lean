module

public import StructureCompetition.BinaryForms.RealModes

/-! The real energy and integrated Bernstein identities with the factor of two on the constant term. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d j : ℕ} {P : ℝ[X]} {A : ℕ → ℂ}

theorem paired_weight (h : FourierData d P A) (hj : j∈Finset.range (d/2+1))
    (w : ℕ → ℝ) : pairedTerm d (fun k => ‖A k‖^2*w k) j=powerAt d A j*w j/2 := by
  rw [Finset.mem_range] at hj
  rw [pairedTerm,powerAt,amplitudeAt]
  by_cases he : 2*j=d
  · rw [ite_eq_right (by omega : ¬2*j<d),ite_eq_left he,ite_eq_left he,ite_eq_left he,
      (h.constant_term he).2]
    ring
  rw [ite_eq_left (by omega : 2*j<d),ite_eq_right he,ite_eq_right he]
  ring

theorem FourierData.reduced (h : FourierData d P A) (w : ℕ → ℝ) (hw : ∀ j≤d, w (d-j)=w j) :
    ∑ j∈Finset.range (d+1), ‖A j‖^2*w j=
      ∑ j∈Finset.range (d/2+1), powerAt d A j*w j/2 := by
  have hh (j) (hj : j≤d) : ‖A (d-j)‖^2*w (d-j)=‖A j‖^2*w j :=
    by rw [h.reflection j hj,Complex.norm_conj,hw j hj]
  rw [←paired_sum d (fun j => ‖A j‖^2*w j) hh]
  exact Finset.sum_congr rfl (fun _ hj => paired_weight h hj w)

theorem FourierData.energy_formula (h : FourierData d P A) (hd : 0<d) :
    energy d P/2^(d-1)=∑ j∈Finset.range (d/2+1), powerAt d A j/(d.choose j:ℝ) := by
  have hg := h.reduced (fun j => (d.choose j:ℝ)⁻¹) (fun j hj => by rw [Nat.choose_symm hj])
  simp only [←div_eq_mul_inv,←Finset.sum_div] at hg
  have hh := h.weighted.trans hg
  rw [show (2:ℝ)^d=2^(d-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hd],←div_div] at hh
  exact (div_left_inj₀ (by norm_num : (2:ℝ)≠0)).mp hh

theorem FourierData.integrated_real (h : FourierData d P A) (hd : 0<d) (hf : Feasible d P) :
    ∑ j∈Finset.range (d/2+1), powerAt d A j*(1+(mode d j/d)^2)/2≤1 := by
  have ht := h.integrated hd hf
  rw [h.reduced _ (fun j hj => by
    rw [show mode d (d-j)= -mode d j by rw [mode,mode,Nat.cast_sub hj];ring,neg_div,neg_sq])] at ht
  exact ht

end
end StructureCompetition.BinaryForms
