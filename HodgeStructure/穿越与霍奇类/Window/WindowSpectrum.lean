import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

open Module
open scoped Classical
noncomputable section
namespace OrderWindow

variable {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def spectrumFull (f : End K V) : Finset K :=
  (show {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite from
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace).toFinset

def active (f : End K V) : Finset K := (spectrumFull f).erase 0

def multiplicity (f : End K V) (μ : K) : ℕ := finrank K (f.maxGenEigenspace μ)

omit [IsAlgClosed K] [CharZero K] in
theorem mem_full {f : End K V} {μ : K} :
    μ ∈ spectrumFull f ↔ f.maxGenEigenspace μ ≠ ⊥ := by
  simp [spectrumFull]

omit [IsAlgClosed K] [CharZero K] in
theorem weight_ne {f : End K V} {μ : K} (h : μ ∈ spectrumFull f) :
    multiplicity f μ ≠ 0 := by
  exact fun he => mem_full.mp h (Submodule.finrank_eq_zero.mp he)

omit [IsAlgClosed K] [CharZero K] in
theorem shifted_block (f : End K V) (μ : K) (j : ℕ) :
    let S := f.maxGenEigenspace μ
    let a : End K S := f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ)
    LinearMap.trace K S (a^j) = (multiplicity f μ : K) * μ^j := by
  intro S a
  have ht : IsNilpotent (a - algebraMap K (End K S) μ) := by
    have he : a - algebraMap K (End K S) μ =
        (f - algebraMap K (End K V) μ).restrict
          (f.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rfl
    rw [he]
    exact f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, LinearMap.trace_one]
    rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
        LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ
          ((Commute.refl a).pow_left _) ht, ih, pow_succ]
    ring

omit [CharZero K] in
theorem power_sum (f : End K V) (j : ℕ) :
    LinearMap.trace K V (f^j) = ∑ μ ∈ spectrumFull f, (multiplicity f μ : K) * μ^j := by
  have hi := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have hfin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have hm := fun μ => f.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right j) μ
  rw [LinearMap.trace_eq_sum_trace_restrict' hi hfin hm]
  apply Finset.sum_congr rfl
  intro μ _
  have h := shifted_block f μ j
  dsimp only at h
  have he := Module.End.pow_restrict (p := f.maxGenEigenspace μ) (f' := f) j
    (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ) (hm μ)
  exact (congrArg (LinearMap.trace K _) he.symm).trans h

theorem card_bound (f : End K V) : (active f).card ≤ finrank K V := by
  have h := power_sum f 0
  simp only [pow_zero, LinearMap.trace_one, mul_one, ← Nat.cast_sum] at h
  have he : finrank K V = ∑ μ ∈ spectrumFull f, multiplicity f μ := Nat.cast_injective (R := K) h
  rw [he]
  refine Finset.card_erase_le.trans ?_
  calc
    _ = ∑ _ ∈ spectrumFull f, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun μ hμ => Nat.one_le_iff_ne_zero.mpr (weight_ne hμ)

omit [CharZero K] in
theorem active_nonempty {f : End K V} (hn : ¬ IsNilpotent f) : (active f).Nonempty := by
  by_contra he
  have ht : f.maxGenEigenspace 0 = ⊤ := by
    apply top_unique
    rw [← f.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ => ?_
    by_cases h : μ = 0
    · rw [h]
    · by_cases hb : f.maxGenEigenspace μ = ⊥
      · rw [hb]
        exact bot_le
      exact False.elim (he ⟨μ, Finset.mem_erase.mpr ⟨h,mem_full.mpr hb⟩⟩)
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at ht
  apply hn
  refine ⟨finrank K V, LinearMap.ext fun x => ?_⟩
  have hx : x ∈ f.genEigenspace 0 ↑(finrank K V) := by rw [ht]; exact Submodule.mem_top
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero] at hx
  exact hx

omit [CharZero K] in
theorem positive_power (f : End K V) {j : ℕ} (hj : 0 < j) :
    LinearMap.trace K V (f^j) = ∑ μ ∈ active f, (multiplicity f μ : K) * μ^j := by
  rw [power_sum, active, Finset.sum_erase _ (by rw [zero_pow hj.ne', mul_zero])]

end OrderWindow
end
