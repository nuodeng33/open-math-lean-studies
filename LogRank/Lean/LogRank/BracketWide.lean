module

public import LogRank.BracketThick

/-! Starting from the unrestricted deterministic problem, choose
one actual subtable for all later projections and both orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype X] [Fintype Y]

def rich (f : X → Y → Bool) (k : ℕ) :=
  let r := (bitMatrix f).rank
  2 ≤ r ∧ 4+40*k ≤ r ∧
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E], ∀ u : Y → E,
    ∀ s t : ℕ, finrank ℝ E < k → k ≤ s → s ≤ r → t ≤ k →
    (deep u s).Nonempty ∧
    (univ.filter fun l : Fin t → X => ¬survives f u s (reserve (64*r) s t) l).card *
      r^(2*k) ≤ Fintype.card X^t

theorem wide (hc : Stable f d (4+40*k)) (hr : 2 ≤ (bitMatrix f).rank) :
    rich f k := by
  have h := stable_size hc hr
  refine ⟨hr,h,?_⟩
  intro E _ _ _ _ _ _ _ _ u s t hd hs hs' ht
  exact multiple hc hr u hd hs hs' (ht.trans (hs.trans hs')) (by omega)

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (k : ℕ) :
    detCommComplexity f ≤ cutoff r (4+40*k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ Fintype.card I ≤ 2^r ∧ Fintype.card J ≤ 2^r ∧
        rich g k ∧ rich (Function.swap g) k := by
  by_cases hd : detCommComplexity f ≤ cutoff r (4+40*k)
  · exact .inl hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀,h₁,h₂,h₃⟩ := small hr (lt_of_not_ge hd)
  exact .inr ⟨I,J,iI,iJ,l,e,h₁,h₂,h₃,wide h h₀,wide h.swap (by rwa [swap_rank])⟩

end LogRank.Bracket
