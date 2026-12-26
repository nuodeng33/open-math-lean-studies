module

public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A target with small correlations against at most N lines

In an N-dimensional real inner product space, fewer than N vectors have
a common unit orthogonal vector. For N independent unit vectors, add dual
vectors one at a time, choosing signs so that their squared norm increases
by at least one per step. The resulting normalized vector has every squared
correlation at most 1/N.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open Module
open scoped RealInnerProductSpace

namespace Correlation

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def read (u : ι → E) : E →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => innerₗ E (u i)

private theorem unit {x : E} (h : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem kernel (u : ι → E) (h : (read u).ker ≠ ⊥) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i, ⟪x,u i⟫ = 0 := by
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨‖v‖⁻¹ • v,unit hne,fun i => ?_⟩
  have he : ⟪u i,v⟫ = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  rw [real_inner_smul_left, real_inner_comm, he, mul_zero]

theorem orthogonal [FiniteDimensional ℝ E] [Fintype ι] (u : ι → E) (h : Fintype.card ι < finrank ℝ E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i, ⟪x,u i⟫ = 0 := by
  apply kernel u
  apply LinearMap.ker_ne_bot_of_finrank_lt
  rwa [Module.finrank_pi]

private theorem dual {u : ι → E} (hu : ∀ i, ‖u i‖ = 1)
    (h : Function.Surjective (read u)) (i : ι) [DecidableEq ι] :
    ∃ v : E, 1 ≤ ‖v‖ ^ 2 ∧ ∀ j, ⟪v,u j⟫ = if j = i then 1 else 0 := by
  obtain ⟨v,hv⟩ := h (Pi.single i 1)
  have he (j : ι) : ⟪v,u j⟫ = if j = i then 1 else 0 := by
    rw [real_inner_comm]
    exact (congrFun hv j).trans (Pi.single_apply i 1 j)
  have h1 := abs_real_inner_le_norm v (u i)
  rw [he, ite_eq_left rfl, abs_one, hu, mul_one] at h1
  exact ⟨v, by nlinarith, he⟩

private theorem signed [DecidableEq ι] {u : ι → E} (hu : ∀ i, ‖u i‖ = 1)
    (h : Function.Surjective (read u)) (s : Finset ι) :
    ∃ v : E, (s.card : ℝ) ≤ ‖v‖ ^ 2 ∧ ∀ j, |⟪v,u j⟫| = if j ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun j => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := dual hu h i
    have hz : ⟪v,u i⟫ = 0 := abs_eq_zero.mp (by simpa [hi] using hv' i)
    rcases le_total 0 ⟪v,w⟫ with hpos|hneg
    · refine ⟨v + w, ?_, fun j => ?_⟩
      · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, norm_add_sq_real]
        linarith
      · rw [inner_add_left, hw']
        by_cases hji : j = i
        · simp [hji,hz]
        · simp [hji,hv']
    · refine ⟨v - w, ?_, fun j => ?_⟩
      · rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, norm_sub_sq_real]
        linarith
      · rw [inner_sub_left, hw']
        by_cases hji : j = i
        · simp [hji,hz]
        · simp [hji,hv']

theorem small [FiniteDimensional ℝ E] [Fintype ι] (u : ι → E) (hu : ∀ i, ‖u i‖ = 1) (hpos : 0 < finrank ℝ E)
    (hcard : Fintype.card ι ≤ finrank ℝ E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i, ⟪x,u i⟫ ^ 2 ≤ 1 / (finrank ℝ E : ℝ) := by
  classical
  by_cases hker : (read u).ker = ⊥
  · have hinj := LinearMap.ker_eq_bot.mp hker
    have hdim : finrank ℝ E = finrank ℝ (ι → ℝ) :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
        (by rwa [Module.finrank_pi])
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    obtain ⟨v,hv,hv'⟩ := signed hu hsur Finset.univ
    rw [Module.finrank_pi] at hdim
    rw [Finset.card_univ, ← hdim] at hv
    have hp : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hpos
    have hne : v ≠ 0 := by
      rintro rfl
      simp at hv
      linarith
    refine ⟨_,unit hne,fun i => ?_⟩
    have hi : |⟪v,u i⟫| = 1 := by simpa using hv' i
    rw [real_inner_smul_left, mul_pow, ← sq_abs ⟪v,u i⟫, hi, one_pow, mul_one,
      inv_pow, ← one_div]
    exact one_div_le_one_div_of_le hp hv
  · obtain ⟨x,hx,hzero⟩ := kernel u hker
    refine ⟨x,hx,fun i => ?_⟩
    rw [hzero, zero_pow (by decide : 2 ≠ 0)]
    positivity

end Correlation

end TensorFrontiers.TR19.Menu
