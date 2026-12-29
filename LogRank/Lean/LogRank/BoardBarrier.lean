module

public import LogRank.BoardLaw

/-! A common distribution and a dense collection of cheap changes already encode the original protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}
variable {S : Finset I} {T : I → B → B}
variable [Fintype X] [Fintype Y] [Fintype B]

variable [Fintype I] [Nonempty I] {M : A → B → Bool}
  {l : Row s X → A}

theorem Common.reduction (ht : Common T) (hm : ∀ u v, M (l u) (e v) = board s f u v)
    (hd : 2*Fintype.card I ≤ 2^s * S.card)
    (hr : (bitMatrix M).rank ≤ (bitMatrix (board s f)).rank + a)
    (hc : ∀ i ∈ S, Computes (Translates.change (T i) M) c) :
    Computes f (c+overhead (bitMatrix f).rank s a) := by
  have hs : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos (by decide) Fintype.card_pos) hd))
  exact reduce_cost (g := fun u => M (l u)) hm hs (ht.dominates e hd)
    ((rank_pullInputs M l id).trans hr) (fun i hi => pull_change M l _ (hc i hi))

theorem Common.separation [Fintype A] (ht : Common T)
    (hm : ∀ u v, M (l u) (e v) = board s f u v)
    (hr : (commMatrix M).rank ≤ (commMatrix (board s f)).rank + a)
    (hf : c + overhead (commMatrix f).rank s a < detCommComplexity f) :
    let cheap := univ.filter fun i => detCommComplexity (Translates.change (T i) M) ≤ c
    2^s * cheap.card < 2*Fintype.card I := by
  intro cheap
  by_contra! h
  have hh (i) (hi : i ∈ cheap) : Computes (Translates.change (T i) M) c :=
    (computes_min _).weaken (mem_filter.mp hi).2
  exact hf.not_ge (ht.reduction hm h hr hh).cost_le

theorem obstruction [Fintype A] [AddGroup B]
    (hm : ∀ u v, M (l u) (e v) = board s f u v)
    (hr : (commMatrix M).rank ≤ (commMatrix (board s f)).rank + a)
    (hf : c + overhead (commMatrix f).rank s a < detCommComplexity f) :
    let cheap := univ.filter fun i : B => detCommComplexity (Translates.change (i+·) M) ≤ c
    2^s * cheap.card < 2*Fintype.card B :=
  translations.separation hm hr hf

end LogRank.Switchboard
