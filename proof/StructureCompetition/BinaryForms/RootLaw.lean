module

public import StructureCompetition.BinaryForms.Double

/-! The full real-root, simplicity and active-count theorem for symmetric binary forms, in every degree at least three. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

theorem LocalMaximum.contact_lower (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 2≤d) : d < 2*(contacts d P).ncard := by
  obtain ⟨hf,_⟩ := contact_count hm.1 hm.2.1 hn
  let S := hf.toFinset
  have hs (t) : t∈S ↔ t∈contacts d P := hf.mem_toFinset
  by_contra! h
  rw [Set.ncard_eq_toFinset_card _ hf] at h
  have hv : S.card+S.card≤d := by rw [←two_mul];exact h
  obtain ⟨y,hy,he⟩ := (Set.Ioo_infinite (show -(π/2)<π/2 by linarith [pi_pos])).exists_notMem_finset S
  have hne : vanishAt S≠0 := by
    have ht := vanish_nonzero (fun t ht => ((hs t).mp ht).1)
      (Ioo_subset_Ioc_self hy) he
    intro hz
    rw [hz] at ht
    simp [traceForm,hom] at ht
  have hq : Form d (vanishAt S^2) := by
    rw [sq]
    exact ((vanish_form S).mul (vanish_form S)).weaken hv
  exact hm.no_double_zero hn hd hq (pow_ne_zero _ hne)
    (fun t ht => padded_square (vanish_form S) hv (vanish_zero ((hs t).mpr ht)))

theorem LocalMaximum.saturated (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d) :
    spectral d P=1 := by
  have h := hm.contact_lower hn hd
  by_contra he
  have hz : contacts d P=∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
    he (le_antisymm hm.2.1 ((show |traceForm d P t|=1 from ht.2).symm.trans_le
      (trace_le d P t)))
  rw [hz,Set.ncard_empty,mul_zero] at h
  omega

theorem LocalMaximum.non_degenerate (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 2≤d) {t : ℝ} (ht : deriv (traceForm d P) t=0) :
    deriv (deriv (traceForm d P)) t≠0 := by
  have hd₁ : deriv (traceForm d P)=traceForm d (rotor d P) :=
    funext fun x => (trace_derivative hm.1 x).deriv
  rw [hd₁] at ht ⊢
  rw [(trace_derivative hm.1.rotor _).deriv]
  obtain ⟨s,hs,c,hc,hx,hy⟩ := projective_angle (cos_sq_add_sin_sq t)
  have he : c^d≠0 := pow_ne_zero _ (abs_ne_zero.mp (hc.trans_ne one_ne_zero))
  have h (Q : ℝ[X]) : traceForm d Q t = c^d*traceForm d Q s := by
    rw [traceForm,hx,hy,hom_scale,traceForm]
  rw [h] at ht ⊢
  exact mul_ne_zero he (hm.critical_simple hn hd ⟨hs,(mul_eq_zero.mp ht).resolve_left he⟩)

/-- The lower integer endpoint (d+2)/2 is the ceiling of (d+1)/2.
The simplicity assertion includes all inactive real critical angles. -/
theorem binary_forms (hd : 3≤d) (hm : LocalMaximum d P) (hn : Nonconstant d P) :
    spectral d P=1 ∧ (rotor d P).Splits ∧ (critical d P).Finite ∧
    (critical d P).ncard=d ∧
    (∀ t, deriv (traceForm d P) t=0 → deriv (deriv (traceForm d P)) t≠0) ∧
    (contacts d P).Finite ∧ (d+2)/2 ≤ (contacts d P).ncard ∧ (contacts d P).ncard≤d := by
  have h : 2≤d := by omega
  obtain ⟨hf,hu⟩ := contact_count hm.1 hm.2.1 hn
  exact ⟨hm.saturated hn h,hm.real_split hn h,(direction_count hm.1.rotor
    (rotor_ne_zero hm.1 hn)).1,hm.critical_count hn h,fun _ => hm.non_degenerate hn h,
    hf,by have := hm.contact_lower hn h;omega,hu⟩

theorem binary_ratio (hd : 3≤d) (hm : LocalMinimum d P) (hs : spectral d P=1)
    (hn : Nonconstant d P) :
    (critical d P).ncard=d ∧
    (∀ t, deriv (traceForm d P) t=0 → deriv (deriv (traceForm d P)) t≠0) ∧
    (d+2)/2 ≤ (contacts d P).ncard ∧ (contacts d P).ncard≤d := by
  obtain ⟨_,_,_,h₁,h₂,_,h₃,h₄⟩ := binary_forms hd (hm.maximum hs) hn
  exact ⟨h₁,h₂,h₃,h₄⟩

end
end StructureCompetition.BinaryForms
