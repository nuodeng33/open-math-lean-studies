import KSFinalDegree
import Mathlib.Data.Nat.Log

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]

variable (F : Family K I A)

def restrict (s : Finset I) : Family K s A where
  E i := F.E i.val
  ν i := F.ν i.val
  nz _ := F.nz _
  sq _ := F.sq _
  anti _ _ h := F.anti _ _ (fun e => h (Subtype.ext e))

variable [Invertible (2:K)]

include F in
theorem size_power [FiniteDimensional K A] [Nontrivial A] :
    2^(Fintype.card I - 1) ≤ Module.finrank K A := by
  let d := Fintype.card I
  have hle : 2*(d/2) ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hle
  have hs' : Fintype.card s = 2*(d/2) := by rw [Fintype.card_coe,hs]
  have hp : 0 < Module.finrank K (F.restrict s).Z := Module.finrank_pos
  have hc := (F.restrict s).rank_central (by omega)
  rw [← hc]
  exact le_trans (Nat.pow_le_pow_right (show 0 < 2 by decide) (show d-1 ≤ Fintype.card s by omega))
    (Nat.le_mul_of_pos_right _ hp)

include F in
theorem size_log [FiniteDimensional K A] [Nontrivial A] :
    Fintype.card I + 1 ≤ Nat.log 2 (Module.finrank K A) + 2 := by
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) F.size_power
  omega

variable [Nontrivial I] (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))

include hL

omit [Fintype I] in
theorem trace_letter_zero (i : I) : L (F.E i) = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  apply F.trace_odd L hL j
  rw [F.τ_letter,ite_eq_right hj]

theorem proj_one : F.proj L 1 = 0 := by
  rw [proj_val]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_one,F.trace_letter_zero L hL,mul_zero,zero_smul]

theorem read_count (J : Adjoint K A) (hJ : J.ρ 1 = 1) :
    (F.response L * J.mask) 1 = (-(2*(Fintype.card I:K))) • (1:A) := by
  change F.response L (J.mask 1) = _
  rw [J.mask_fixed hJ,F.response_val,F.proj_one L hL,smul_zero,zero_sub]
  simp only [τ_one,Finset.sum_const,Finset.card_univ,neg_smul,mul_smul,Nat.cast_smul_eq_nsmul]

end Family
end
end KSFinal
