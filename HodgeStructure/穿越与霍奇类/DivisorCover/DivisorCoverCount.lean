import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace DivisorCover
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {p r : ℕ}

def filled (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r p : ℕ) :=
  ∃ f : Sym (Fin r) p → V, span K (Set.range f) = ⊤

theorem slot_count (r p : ℕ) : Fintype.card (Sym (Fin r) p) = (r+p-1).choose p := by
  rw [Sym.card_sym_eq_choose,Fintype.card_fin]

theorem capacity (h : filled K V r p) : finrank K V ≤ (r+p-1).choose p := by
  obtain ⟨f,hf⟩ := h
  have hs : finrank K (span K (Set.range f)) ≤ Fintype.card (Sym (Fin r) p) :=
    finrank_range_le_card f
  rwa [hf, finrank_top,slot_count] at hs

theorem choose_basis [FiniteDimensional K V] (h : finrank K V ≤ (r+p-1).choose p) :
    filled K V r p := by
  classical
  rw [← slot_count] at h
  let b := finBasis K V
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (finrank K V)) ≤ Fintype.card (Sym (Fin r) p) by
      simpa only [Fintype.card_fin] using h)
  let f := Function.extend e b (fun _ => (0 : V))
  refine ⟨f,eq_top_iff.mpr ?_⟩
  rw [← b.span_eq]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨e i,e.injective.extend_apply b _ i⟩

theorem exact_count [FiniteDimensional K V] :
    filled K V r p ↔ finrank K V ≤ (r+p-1).choose p :=
  ⟨capacity,choose_basis⟩

end DivisorCover
