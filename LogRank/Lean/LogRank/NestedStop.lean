module

public import LogRank.NestedPatch

/-! Exclude every sufficiently frequent family of lists that could save the last bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}
variable {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
  {i : Fin r → X} {j : Fin r → Y} {w : Fin m → Z} {W : Words Z m}

/-- The tested length n is positive and at most a. The alphabet has
between three quarters of 2^n and 2^n elements, including r singletons. -/
structure Shape (a p n r m : ℕ) : Prop where
  pos : 0 < n
  len : n ≤ a
  low : p ≤ r
  size : r+m ≤ 2^n
  high : 3*2^n ≤ 4*(r+m)

theorem Shape.bound (q : Shape a p n r m) : r+m ≤ 2^a :=
  q.size.trans (Nat.pow_le_pow_right (by decide) q.len)

variable [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Z]

/-- A dense family cannot have short protocols on all its lists.
This uses the diagonal law and never assumes that the inputs are independent. -/
theorem stop (hij : ∀ v u, f (i v) (j u) = decide (v=u))
    (hw : PolygonXC.Width (bitMatrix f) r)
    (hd : Rare (fun x y => f (l x) (e y)) (price a))
    (q : Shape a p n r m)
    (hW : Fintype.card Z^m ≤ 2^(3*a+5+a*m)*W.card)
    (hu : ∀ w ∈ W, Computes (table f i j l e w) n) : False := by
  have hn := q.pos
  obtain _ | t := n
  · omega
  obtain ⟨R,C,hp,hs⟩ := common hij hw q.len q.size q.high le_rfl hW hu
  have hz := card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Z)).trans_le hs))
  obtain ⟨T,_,ht,G,hG⟩ := leaf hp l e hz (a := false) (fun z u =>
    ⟨(mem_filter.mp u).2.1,(mem_filter.mp u).2.2,hd.diag z⟩)
  have hv := hd.thin T (fun x hx y hy => G.property _ (hG x hx).1 _ (hG y hy).2)
  apply hv.not_ge
  apply (hs.trans (Nat.mul_le_mul_left _ ht)).trans
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := q.len;unfold price;omega))

end LogRank.Nested
