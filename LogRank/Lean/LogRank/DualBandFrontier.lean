module

public import LogRank.DualBandFour

/-! The closed Pareto region for a Boolean cube and two freely chosen proper linear subspaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module

variable [Fintype X] {r s r' s' : ℝ}

theorem Region.mono (h : Region X r s) (hr : r ≤ r') (hs : s ≤ s') :
    Region X r' s' := by
  obtain ⟨U,V,hu,hv,he⟩ := h
  exact ⟨U,V,hu,hv,fun w => (he w).imp (fun a => a.mono hr) (fun a => a.mono hs)⟩

theorem Region.swap (h : Region X r s) : Region X s r := by
  obtain ⟨U,V,hu,hv,he⟩ := h
  exact ⟨V,U,hv,hu,fun w => (he w).symm⟩

theorem endpoint (h : 4 ≤ Fintype.card X) : Region X 0 (1/4) := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card X by simpa using h)
  exact build p (a := 1) (by norm_num) fun w => by
    rw [mul_zero,show (2*1+2)*(1/4:ℝ)=1 by norm_num]
    exact (vertices p w).1

theorem middle (h : 4 ≤ Fintype.card X) : Region X (1/6) (1/6) := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card X by simpa using h)
  exact build p (a := 2) (by norm_num) fun w => by norm_num;exact (vertices p w).2

theorem Region.lower (h : Region X r s) (hs : s < 1/4) : 1/6 ≤ r := by
  obtain ⟨U,V,hu,hv,he⟩ := h
  obtain ⟨w,h₁,h₂⟩ := asymmetric hu hv
  by_contra! hn
  exact (he w).elim (h₁.blocks hn) (h₂.blocks hs)

theorem frontier (h : 4 ≤ Fintype.card X) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Region X r s ↔ 1/4 ≤ r ∨ 1/4 ≤ s ∨ 1/6 ≤ r ∧ 1/6 ≤ s := by
  constructor
  · intro he
    by_cases h₁ : 1/4 ≤ r
    · exact Or.inl h₁
    by_cases h₂ : 1/4 ≤ s
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr ⟨he.lower (lt_of_not_ge h₂),he.swap.lower (lt_of_not_ge h₁)⟩)
  rintro (h₁|h₂|⟨h₃,h₄⟩)
  · exact (endpoint h).swap.mono h₁ hs
  · exact (endpoint h).mono hr h₂
  exact (middle h).mono h₃ h₄

end LogRank.DualBand
