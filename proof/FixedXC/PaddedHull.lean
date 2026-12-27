module

public import FixedXC.ConicMenu
import Mathlib.LinearAlgebra.StdBasis

/-! Extend a finite subset of the unit cube to any admissible linear rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Library

/-- Adjoin coordinate vectors outside the current span until its dimension is `w`. -/
theorem padded_hull {n w : ℕ} {K : Set (Fin n → ℝ)}
    (hf : K.Finite) (hb : ∀ x ∈ K, Conic.Box x) (hw : Set.finrank ℝ K ≤ w) (hn : w ≤ n) :
    ∃ L : Set (Fin n → ℝ), L.Finite ∧ K ⊆ L ∧ (∀ x ∈ L, Conic.Box x) ∧ Set.finrank ℝ L = w := by
  induction w, hw using Nat.le_induction with
  | base => exact ⟨K, hf, Set.Subset.rfl, hb, rfl⟩
  | succ w _ ih =>
    obtain ⟨L, hL, hsub, hbox, hr⟩ := ih (Nat.le_of_succ_le hn)
    have hex : ∃ i, Pi.basisFun ℝ (Fin n) i ∉ Submodule.span ℝ L := by
      by_contra! h
      have ht : Submodule.span ℝ L = ⊤ := by
        rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact h i
      rw [Set.finrank, ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨_, hL.insert (Pi.basisFun ℝ (Fin n) i), hsub.trans (Set.subset_insert _ _), ?_, ?_⟩
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · intro j
        rw [Pi.basisFun_apply, Pi.single_apply]
        split <;> simp
      · exact hbox x hx
    · rw [Set.finrank, Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton hi]
      exact congrArg Nat.succ hr

end FixedXC.Library
