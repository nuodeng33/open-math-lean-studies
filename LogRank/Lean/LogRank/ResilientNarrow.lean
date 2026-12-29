module

public import LogRank.ResilientHeavy

/-! Even after a low-rank change, a rectangle of low rank must have a short side. In particular, every larger square contains both colors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}
variable [Fintype X] [Fintype Y] {l : X ↪ Fin m} {e : Y ↪ Fin m} {G : X → Y → Bool}

def Narrow (G : X → Y → Bool) (k h : ℕ) :=
  ∀ (A : Finset X) (B : Finset Y), (commMatrix (Subtable.cut G A B)).rank ≤ k →
    A.card ≤ h ∨ B.card ≤ h

def cap (r d k : ℕ) := (4*(r+d+k)-1)/7

omit [Fintype X] in
theorem narrow (hf : Both F r 8) (hr : (commMatrix F).rank = r)
    (hd : Error F l e G d) (hk : 4*(d+k) ≤ 3*r) (hr' : 2 ≤ r) :
    Narrow G k (cap r d k) := by
  intro A B hl
  by_contra! hn
  have ht : cap r d k + 1 ≤ r := by unfold cap;omega
  have hh := test hf hr hd A B (Nat.succ_pos _) ht hn.1 (Nat.succ_pos _) ht hn.2 hl
  unfold cap at hh
  omega

omit [Fintype X] [Fintype Y] in
theorem Narrow.both_colors (hp : Narrow G k h) (hk : 0 < k)
    (A : Finset X) (B : Finset Y) (ha : h < A.card) (hb : h < B.card) (a : Bool) :
    ∃ x ∈ A, ∃ y ∈ B, G x y = a := by
  by_contra! hn
  have ht : ∀ (x : A) (y : B), G x y = !a := by
    intro x y
    have hs := hn x x.property y y.property
    cases a <;> cases he : G x y <;> simp [he] at hs ⊢
  have hh := bit_block_rank (f := G) (Subtype.val : A → X) (Subtype.val : B → Y) ht
  have hf : (!a).toNat ≤ 1 := by cases a <;> decide
  exact (hp A B (hh.trans (hf.trans hk))).elim ha.not_ge hb.not_ge

end LogRank.Resilient
