import ConeActionEvaluate
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace ConeAction

open MvPolynomial

variable {I J K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Finite I] [Fintype J] {P : J → MvPolynomial I K}

omit [Fintype J] in
theorem unit_span (h : ∀ x : I → L, ∃ j, aeval x (P j) ≠ 0) :
    Ideal.span (Set.range P) = ⊤ := by
  by_contra hh
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ hh
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hM
  obtain ⟨j,hj⟩ := h x
  have hmem : P j ∈ M := hm (Ideal.subset_span (Set.mem_range_self j))
  rw [hx, mem_vanishingIdeal_singleton_iff] at hmem
  exact hj hmem

theorem bezout (h : ∀ x : I → L, ∃ j, aeval x (P j) ≠ 0) :
    ∃ Q : J → MvPolynomial I K, ∑ j, Q j * P j = 1 := by
  have hmem : (1 : MvPolynomial I K) ∈ Ideal.span (Set.range P) := by
    rw [unit_span h]; exact Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun (MvPolynomial I K)).mp hmem

def covers (A : I → ℝ) (B : J → ℝ) (Q : J → MvPolynomial I K) (D : ℝ) :=
  ∀ j, ∀ d ∈ (Q j).support, B j + mass A d ≤ D

omit [Finite I] in
theorem bounded (A : I → ℝ) (B : J → ℝ) (Q : J → MvPolynomial I K) :
    ∃ D : ℝ, 0 < D ∧ covers A B Q D := by
  let s := Finset.univ.sigma (fun j => (Q j).support)
  let g := fun u : Σ _ : J, (I →₀ ℕ) => B u.1 + mass A u.2
  obtain ⟨c, hc⟩ := (s.finite_toSet.image g).bddAbove
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro j d hd
  have hm : (⟨j,d⟩ : Σ _ : J, (I →₀ ℕ)) ∈ s := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hd⟩
  exact le_trans (hc ⟨_, hm, rfl⟩) (le_max_right _ _)

end ConeAction
