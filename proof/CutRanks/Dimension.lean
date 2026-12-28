module

public import CutRanks.Fixed
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open Module Submodule
open scoped Pointwise

variable {ι K : Type} [Field K] {V U : Space K} {m n : ℕ}

/-- Always carry the finiteness proof along with the numerical bound.
The ambient polynomial space itself is infinite-dimensional. -/
structure Bound (V : Space K) (m : ℕ) : Prop where
  finite : FiniteDimensional K V
  le : finrank K V ≤ m

lemma Bound.weaken (h : Bound V n) (le : n ≤ m) : Bound V m := ⟨h.finite,h.le.trans le⟩

lemma Bound.mono (h : Bound V n) (smaller : U ≤ V) : Bound U n := by
  have := h.finite
  exact ⟨Submodule.finiteDimensional_of_le smaller,(Submodule.finrank_mono smaller).trans h.le⟩

lemma Bound.sup (h : Bound V n) (g : Bound U m) : Bound (V ⊔ U) (n+m) := by
  have := h.finite
  have := g.finite
  have he := Submodule.finrank_sup_add_finrank_inf_eq V U
  have := h.le
  have := g.le
  exact ⟨inferInstance,by omega⟩

lemma columns [Fintype ι] (f : ι → K[X]) : Bound (span K (Set.range f)) (Fintype.card ι) := by
  have hi := Set.finite_range f
  refine ⟨Module.Finite.span_of_finite K hi,(finrank_span_le_ncard _ hi).trans ?_⟩
  rw [←Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans_eq (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])

lemma finite_generators (h : FiniteDimensional K V) :
    ∃ f : Fin (finrank K V) → K[X], V = span K (Set.range f) := by
  let b := Module.finBasis K V
  refine ⟨V.subtype ∘ b,?_⟩
  have e := congrArg (Submodule.map V.subtype) b.span_eq
  rw [Submodule.map_span,Submodule.map_subtype_top,←Set.range_comp] at e
  exact e.symm

lemma Bound.mul (h : Bound V n) (g : Bound U m) : Bound (V*U) (n*m) := by
  obtain ⟨f,hf⟩ := finite_generators h.finite
  obtain ⟨u,hu⟩ := finite_generators g.finite
  let p := fun i : Fin (finrank K V) × Fin (finrank K U) => f i.1 * u i.2
  have eq : V*U = span K (Set.range p) := by
    conv_lhs => rw [hf,hu,Submodule.span_mul_span]
    apply congrArg (span K)
    apply Set.ext
    intro x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
    rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  rw [eq]
  apply (columns p).weaken
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul h.le g.le

lemma Bound.sharp (h : Bound V n) : Bound V (finrank K V) := ⟨h.finite,le_rfl⟩

end
end MultiplicationBudget.CutRanks
