module

public import LogRank.MarginDirection

/-!
A dimension-free protocol from local geometric margins. A
restriction can choose a new large piece, feature dimension
and factorization.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive

variable {X Y I J : Type} {f : X → Y → Bool} {a B R : ℕ}

def Available (f : X → Y → Bool) (B a : ℕ) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (l : U → X) (r : V → Y), Piece (fun u v => f (l u) (r v)) B a

theorem Available.pull (h : Available f B a) (l : I → X) (r : J → Y) :
    Available (fun i j => f (l i) (r j)) B a :=
  fun _ _ _ _ _ _ u v => h _ _ (l ∘ u) (r ∘ v)

theorem Separates.available (h : Separates f B) : Available f B 0 :=
  fun _ _ _ _ _ _ l r => (h.pull l r).whole

theorem Available.swap (h : Available f B a) : Available (Function.swap f) B a := by
  intro U V i j _ _ l r
  obtain ⟨A,D,hc,hs⟩ := h _ _ r l
  exact ⟨D,A,by rwa [Nat.mul_comm (Fintype.card U),Nat.mul_comm D.card],hs.swap⟩

theorem Available.direction [Fintype X] [Fintype Y] (h : Available f B a)
    (hb : 0 < B) (hr : 4 ≤ R) (hf : (bitMatrix f).rank ≤ R) :
    Direction f ((R+1)/2) (2^charge a B R) := by
  apply SignTest.direction hr hf hb
  intro A D ha hd
  let _ := ha.to_subtype
  let _ := hd.to_subtype
  exact h ↥A ↥D Subtype.val Subtype.val

def allowance (a B R : ℕ) := charge a B R + height R

def ClassCost (B a R c : ℕ) :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Available f B a → (bitMatrix f).rank ≤ R → Computes f c

theorem stage {c : ℕ} (hb : 0 < B) (hr : 4 ≤ R)
    (next : ClassCost B a ((R+1)/2) c) : ClassCost B a R (allowance a B R + c) := by
  intro X Y _ _ f h hf
  obtain ⟨n,m,hn,hm,l,r,_,_,_,ht,_,hw,_⟩ := finite_reduction f
  let g := fun i j => f (l i) (r j)
  have hg : Available g B a := h.pull _ _
  have hs := hg.direction hb hr (ht.trans_le hf)
  have hc : 2^charge a B R * (R+1) ≤ 2^allowance a B R := by
    unfold allowance
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height R)
  have hl : 2^(bitMatrix f).rank < 2^(R+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  apply (hw _).mp
  rcases hs with hx|hy
  · exact hx.compute (Nat.two_pow_pos _) (by rw [Fintype.card_fin]; exact hn.trans_lt hl)
      hc g (fun _ hs => next _ _ _ (hg.pull _ _) hs)
  exact (hy.compute (Nat.two_pow_pos _) (by rw [Fintype.card_fin]; exact hm.trans_lt hl)
    hc (Function.swap g) (fun _ hs => next _ _ _ (hg.swap.pull _ _) hs)).swap

end LogRank.SignTest
