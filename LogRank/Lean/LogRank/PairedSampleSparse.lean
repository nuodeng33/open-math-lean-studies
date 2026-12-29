module

public import LogRank.PairedSampleCommon

/-! A single sparse color distribution rules out a dense family of inexpensive samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
    {c : Bool} {W : Words Z m}

/-- A uniform list of c-cells meeting each legal rectangle rarely. -/
structure SparsePairs (f : X → Y → Bool) (l : Z → X) (e : Z → Y)
    (c : Bool) (a : ℕ) : Prop where
  diag : ∀ z, f (l z) (e z) = c
  thin : ∀ S : Finset Z, (∀ x ∈ S, ∀ y ∈ S, f (l x) (e y) = c) →
    2^(Nested.price a)*S.card < Fintype.card Z

theorem SparsePairs.flip (h : SparsePairs f l e c a) :
    SparsePairs (Function.swap f) e l c a :=
  ⟨h.diag,fun S hs => h.thin S fun _ i _ j => hs _ j _ i⟩

theorem SparsePairs.hits (h : SparsePairs f l e c a) (x : X) :
    2^(Nested.price a)*(univ.filter fun z => l z = x).card < Fintype.card Z := by
  apply h.thin
  intro i hi j hj
  rw [(mem_filter.mp hi).2,← (mem_filter.mp hj).2]
  exact h.diag j

variable [Fintype X] [Fintype Y] [Nonempty Z]

theorem stop (hr : (commMatrix f).rank ≤ r) (q : Size a r n m)
    (h : SparsePairs f l e c a)
    (hW : Fintype.card Z^m ≤ 2^(3*a+5+a*m)*W.card)
    (hu : ∀ w ∈ W, Computes (sample f l e w) n) : False := by
  have hn := q.min
  obtain _ | t := n
  · omega
  obtain ⟨R,C,hp,hs⟩ := common hr q hW hu
  have hz := card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Z)).trans_le hs))
  obtain ⟨T,_,ht,G,hG⟩ := Tally.leaf hp l e hz (a := c) (fun z u =>
    ⟨(mem_filter.mp u).2.1,(mem_filter.mp u).2.2,h.diag z⟩)
  have hv := h.thin T (fun x hx y hy => G.property _ (hG x hx).1 _ (hG y hy).2)
  apply hv.not_ge
  apply (hs.trans (Nat.mul_le_mul_left _ ht)).trans
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := q.hi;unfold Nested.price;omega))

end LogRank.PairedSample
