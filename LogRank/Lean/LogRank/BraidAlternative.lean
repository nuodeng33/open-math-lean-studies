module

public import LogRank.BraidRules

/-! An unrestricted dichotomy for ordinary real bit rank. The spaces
are specified after the common rectangle, before the choice of a basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

variable [Fintype X] [Fintype Y]

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (k : ℕ) :
    detCommComplexity f ≤ cutoff r (320+230*k) ∨
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ rigid g k ∧ rigid (Function.swap g) k := by
  by_cases hd : detCommComplexity f ≤ cutoff r (320+230*k)
  · exact .inl hd
  rw [show 320+230*k = (64+46*k)*(2*2+1) by omega] at hd
  obtain ⟨I,J,iI,iJ,l,e,h,h₀⟩ := select (d:=2) (a:=64+46*k) hr (lt_of_not_ge hd)
  exact .inr ⟨I,J,iI,iJ,l,e,(rank_pullInputs f l e).trans hr,rules h h₀,
    rules h.swap (by rwa [swap_rank])⟩

end LogRank.Braid
