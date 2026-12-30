import KSFinalFilter32

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 8 ∨ Fintype.card I = 9) (hn : Fintype.card N = 32)

include hd hn hf

theorem all_allowed (j : allowed (Fintype.card I)) :
    let H := (adjoint C hc).mask
    let P := F.proj (tr K N)
    let R := F.response (tr K N) * H
    ∃ x : Square K N, x ≠ 0 ∧ H x = x ∧ R x = signLevel K (Fintype.card I) j.val • x ∧ P x = 0 := by
  obtain ⟨hle,hne,hpar⟩ := allowed_iff.mp j.property
  have hh : j.val ≤ (Finset.univ : Finset I).card := by rw [Finset.card_univ];exact hle
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hh
  rw [← hs] at hne hpar ⊢
  obtain ⟨x,hx,hf',hτ⟩ := F.selfadjoint_signs C hc hf hd hn s hpar
  have hh := (adjoint C hc).mask_fixed hf'
  exact ⟨x,hx,hh,F.residual_eigen (adjoint C hc) (tr K N) Matrix.trace_mul_comm s x hτ hh hne,
    F.proj_residual (tr K N) Matrix.trace_mul_comm s x hτ hne⟩

open Polynomial

theorem degree_thirty_two :
    let H := (adjoint C hc).mask
    let P := F.proj (tr K N)
    let R := F.response (tr K N) * H
    let d := (allowed (Fintype.card I)).card
    (∃ p : Polynomial K, aeval R p * H = P ∧ p.natDegree = d) ∧
      (∀ p : Polynomial K, aeval R p * H = P → d ≤ p.natDegree) := by
  let l := residuals K (Fintype.card I)
  let c := filterValue (signal K (Fintype.card I) 32) l
  have hne : c ≠ 0 := filter_ne _ _ (separates_residuals _ _ (by decide))
  constructor
  · refine ⟨Polynomial.C c⁻¹ * filterPoly l,?_,?_⟩
    · rw [map_mul,aeval_C,run_as_polynomial,mul_assoc,
        F.filter_thirty_two C hc hf hd hn, ← Algebra.smul_def]
      exact inv_smul_smul₀ hne _
    · rw [natDegree_C_mul (inv_ne_zero hne),filter_degree]
      simp [l,residuals]
  · intro p hp
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have h1 : tr K N 1 = (32:ℕ) := by rw [← hn];exact Matrix.trace_one
    have hv : tr K N 1 ≠ 0 := by rw [h1]; norm_num
    have hp0 : F.proj (tr K N) ≠ 0 := by
      intro he
      obtain ⟨i⟩ := hi
      have h := F.proj_letter (tr K N) Matrix.trace_mul_comm hv i
      rw [he,LinearMap.zero_apply] at h
      exact (F.isUnit i).ne_zero h.symm
    have h := degree_lower _ _ _ hp0 _ (allowed_injective (K := K) (Fintype.card I))
      (F.all_allowed C hc hf hd hn) p hp
    rw [Fintype.card_coe] at h
    exact h
end Family
end
end KSFinal
