module

public import LocalFlags.Actual

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open Finset IsLocalRing

variable {K : Type} [Field K] [CharZero K] {P : Route K} {D : Finset ℕ}
  {i n bound a b z : ℕ} {O : ValuationSubring K} {v : ℕ → K[X]}

structure Selection (P : Route K) (i : ℕ) (D : Finset ℕ) (a b z : ℕ) : Prop where
  left : a ∈ D
  right : b ∈ D
  order : b ≤ a
  fresh : z ∉ D
  lead : a+b ∈ insert z D
  ordinary : State P (i+1) (insert z D)
  special : ∃ p q : ℕ, charge D a b z + p + q ≤ P.loss ⊤ i ∧
    Offers D (threshold a b z) p q (possible P i D)

theorem make_selection {L : Type} [Field L] [CharZero L]
    {S : Directions L} {w : D → ℕ → L} {x y : D} {f g : L[X]}
    (h : Data S w x y z f g) (order : y.val ≤ x.val)
    (rank : 2*D.card ≤ P.loss ⊤ i + joint S (coordinates D f) (coordinates D g) + 2)
    (hz : z ∉ D) (hit : x.val+y.val ∈ insert z D) (next : State P (i+1) (insert z D))
    (lift : ∀ s t, Paired ⊤ S (coordinates D f) (coordinates D g) s t → possible P i D s t) :
    Selection P i D x.val y.val z :=
  ⟨x.property,y.property,order,hz,hit,next,_,_,h.account rank,(h.pairs order).mono lift⟩

theorem choose (valid : P.Valid bound n) (hi : i < n) (state : State P i D) :
    ∃ a b z : ℕ, Selection P i D a b z := by
  obtain ⟨O,rat,v,tab,still⟩ := state
  obtain ⟨B,e,rational,x,y,f,g,E,sub,hit,next,rank⟩ := ordinary_pair valid hi rat tab still
  have := rational.characteristic
  obtain ⟨z,hz,rfl⟩ := record_insert valid hi (show Record P i O D from ⟨v,tab,still⟩) next sub
  have ready : State P (i+1) (insert z D) := ⟨B,rational,next⟩
  obtain ⟨u,ext,_⟩ := next
  have gate := valid.gate i hi
  have member : P.f i*P.g i ∈ P.V (i+1) := valid.product_mem (Nat.lt_succ_self i) hi
  have data := specializes e tab still gate.left gate.right
    (valid.mono (Nat.le_succ i) hi) member f g ext
  have use (s t : D) := @use_reduced K _ _ P D i n bound O B v _ valid hi rat tab still e
    x y s t f g
  have first := normalized_read (e.table tab still) gate.left f
  have second := normalized_read (e.table tab still) gate.right g
  rw [←first,←second] at rank
  rcases le_total y.val x.val with order|order
  · refine ⟨_,_,_,make_selection data order rank hz hit ready ?_⟩
    intro s t allowed
    apply use s t
    rwa [←first,←second]
  rw [joint_swap] at rank
  refine ⟨_,_,_,make_selection data.swap order rank hz (by rw [add_comm];exact hit) ready ?_⟩
  intro s t allowed
  obtain ⟨L,up,h₁,h₂⟩ := allowed
  apply reverse_possible
  apply use t s
  rw [←first,←second]
  exact ⟨L,up,h₂,h₁⟩

end
end MultiplicationBudget.LocalFlags
