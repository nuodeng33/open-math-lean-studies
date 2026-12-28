module

public import ReverseBounds.Over
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


variable {K : Type} [Field K] [CharZero K] {s : Finset K} {x : K}

abbrev generated (s : Finset K) := IntermediateField.adjoin ℚ (s : Set K)

theorem generated_mono {t : Finset K} (h : s ⊆ t) : generated s ≤ generated t :=
  IntermediateField.adjoin.mono ℚ _ _ h

theorem in_generated (h : x ∈ s) : x ∈ generated s :=
  IntermediateField.subset_adjoin ℚ _ h

lemma algebraic_generated (h : x ∈ generated s) :
    IsAlgebraic (Algebra.adjoin ℚ (s:Set K)) x := by
  let A := Algebra.adjoin ℚ (s:Set K)
  have known (a : K) (ha : a ∈ A) : IsAlgebraic A a :=
    isAlgebraic_algebraMap (A := K) (⟨a,ha⟩ : A)
  induction h using IntermediateField.adjoin_induction with
  | mem a ha => exact known a (Algebra.subset_adjoin ha)
  | algebraMap c => exact known _ (A.algebraMap_mem c)
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv

theorem param_bound {r : ℕ} {v : Fin r → K}
    (h : AlgebraicIndependent ℚ v) (hv : ∀ i, v i ∈ generated s) :
    r ≤ s.card := by
  let M := AlgebraicIndependent.matroid ℚ K
  have hi : M.Indep (Set.range v) :=
    AlgebraicIndependent.matroid_indep_iff.mpr
      ((algebraicIndependent_subtype_range h.injective).mpr h)
  have hc : Set.range v ⊆ M.closure (s:Set K) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (algebraic_generated (hv i))
  have le := M.eRk_mono hc
  rw [M.eRk_closure_eq,hi.eRk_eq_encard,h.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at le
  have hu := le.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hu
  exact_mod_cast hu

end
end MultiplicationBudget.ReverseBounds
