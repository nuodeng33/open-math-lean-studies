import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max

noncomputable section
namespace RankJump
open Submodule Module

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable {σ : Type} [LinearOrder σ]

def prior (K : Type*) [Field K] [Module K A] (a : σ → A) (s : Finset σ) (x : σ) :
    Submodule K A :=
  span K (a '' {y | y ∈ s ∧ y < x})

theorem prior_more (a : σ → A) {s t : Finset σ} {x : σ} (h : s ⊆ t) :
    prior K a s x ≤ prior K a t x := by
  exact span_mono (Set.image_mono (fun _ e => ⟨h e.1,e.2⟩))

theorem pivots (p : Submodule K A) [FiniteDimensional K (A ⧸ p)]
    (a : σ → A) (s : Finset σ) :
    ∃ e : Finset σ, e.card ≤ finrank K (span K ((p.mkQ ∘ a) '' (s : Set σ))) ∧
      ∀ x ∈ s, x ∉ e → ∃ u ∈ prior K a s x, a x - u ∈ p := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅,Nat.zero_le _,fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | insert x s lt ih =>
    obtain ⟨e,size,b⟩ := ih
    have hs : s ⊆ insert x s := Finset.subset_insert _ _
    have hold (y : σ) (hy : y ∈ s) (ey : y ∉ e) :
        ∃ u ∈ prior K a (insert x s) y, a y - u ∈ p := by
      obtain ⟨u,hu,hp⟩ := b y hy ey
      exact ⟨u,prior_more a hs hu,hp⟩
    by_cases h : p.mkQ (a x) ∈ span K ((p.mkQ ∘ a) '' (s : Set σ))
    · refine ⟨e,size.trans (Submodule.finrank_mono
        (span_mono (Set.image_mono (show (s : Set σ) ⊆ ↑(insert x s : Finset σ)
          from fun _ hy => hs hy)))),?_⟩
      intro y hy ey
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [Set.image_comp,← Submodule.map_span] at h
        obtain ⟨u,hu,v⟩ := h
        refine ⟨u,?_,(Submodule.Quotient.eq p).mp v.symm⟩
        unfold prior
        apply span_mono _ hu
        exact Set.image_mono (fun z hz => ⟨hs hz, lt z hz⟩)
      · exact hold y hy ey
    · refine ⟨insert x e,?_,?_⟩
      · rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert,
          sup_comm,Function.comp_apply,Submodule.finrank_sup_span_singleton h]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ size)
      · intro y hy ey
        rw [Finset.mem_insert] at hy ey
        exact hold y (hy.resolve_left (fun t => ey (Or.inl t))) (fun g => ey (Or.inr g))

end RankJump
