module

public import LogRank.EchoSelect

/-! Select actual inputs after collapsing duplicate types. The
number of indices on either side is bounded by the original rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y]

theorem small (hr : (commMatrix f).rank ≤ r)
    (hd : cutoff r a < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (l : I ↪ X) (e : J ↪ Y),
      let g := fun i j => f (l i) (e j)
      Stable g 0 a ∧ 2 ≤ (bitMatrix g).rank ∧ (bitMatrix g).rank ≤ r ∧
        Fintype.card I ≤ 2^r ∧ Fintype.card J ≤ 2^r := by
  have hh : (commMatrix (reduced f)).rank ≤ r := by
    rwa [matrix_eq,reduced_rank]
  have ht : cutoff r a < detCommComplexity (reduced f) :=
    hd.trans_le ((reduced_computes f).mp (computes_min _)).cost_le
  obtain ⟨I,J,iI,iJ,l,e,h₀,h₁⟩ := choose_stable hh ht
  let u : I ↪ X := l.trans ⟨representative f,representative_injective _⟩
  let v : J ↪ Y := e.trans ⟨representative (Function.swap f),representative_injective _⟩
  have hp : 2^(bitMatrix f).rank ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  refine ⟨I,J,iI,iJ,u,v,?_,?_,(rank_pullInputs f u v).trans hr,
    (Fintype.card_le_of_injective l l.injective).trans ((row_card f).trans hp),
    (Fintype.card_le_of_injective e e.injective).trans ((column_card f).trans hp)⟩
  · exact h₀
  exact h₁

end LogRank.Echo
