module

public import LogRank.FoldSumAlphabet

/-! Taking words preserves a square of letter embeddings with exact intersection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Matrix Jet Grade
open scoped Classical

variable {Z V I A : Type} {d : ℕ}
    {e : Z ↪ V} {f : Z ↪ I} {i : V ↪ A} {j : I ↪ A}

private theorem list_overlap (h : ∀ {a b}, j a = i b → a ∈ Set.range f)
    (a : List I) (b : List V) (he : a.map j = b.map i) :
    ∃ c : List Z, c.map f = a := by
  induction a generalizing b with
  | nil => exact ⟨[],rfl⟩
  | cons x a ih =>
    cases b with
    | nil => cases he
    | cons y b =>
      obtain ⟨hxy,hab⟩ := List.cons.inj he
      obtain ⟨z,hz⟩ := h hxy
      obtain ⟨c,hc⟩ := ih b hab
      exact ⟨z::c,by rw [List.map_cons,hz,hc]⟩

theorem along_overlap (h : ∀ {a b}, j a = i b → a ∈ Set.range f)
    {a : Key I d} (ha : along d j a ∈ Set.range (along d i)) :
    a ∈ Set.range (along d f) := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,hc⟩ := list_overlap h a.val b.val (congrArg Subtype.val hb.symm)
  have hl : c.length ≤ d := by
    rw [← List.length_map (f := f),hc]
    exact a.property
  exact ⟨⟨c,hl⟩,Subtype.ext hc⟩

theorem inject_overlap [Fintype Z] [Fintype V] [Fintype A]
    (h : ∀ {a b}, j a = i b → a ∈ Set.range f) (he : e.trans i = f.trans j) (d : ℕ) :
    (inject d j)ᵀ * inject d i = inject d f * (inject d e)ᵀ := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec,← mulVec_mulVec,inject_pull]
  by_cases ha : a ∈ Set.range (along d f)
  · obtain ⟨b,rfl⟩ := ha
    rw [← along_trans,← he,along_trans,inject_mulVec,inject_mulVec,inject_pull]
  rw [inject_zero f _ _ ha,inject_zero i _ _ (fun h' => ha (along_overlap h h'))]

namespace Amalgam

theorem intersection [Fintype Z] [Fintype V] [Fintype I] (e : Z ↪ V) (f : Z ↪ I) (d : ℕ) :
    (inject d (right e f))ᵀ * inject d (left V f) = inject d f * (inject d e)ᵀ :=
  inject_overlap (overlap e f) (shared e f) d

end Amalgam

end LogRank.Fold
