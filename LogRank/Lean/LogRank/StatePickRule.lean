module

public import LogRank.StatePickConflict

/-! Rank bounds are optional. Only the initial entropy on the designated rows enters the price of the spectral test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

def Ready (f : X → Y → Bool) (p a : ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (z : Matrix X Z ℝ) (P : X → Finset Y)
    (S : Finset X) (d q n k h : ℕ),
    Fintype.card X ≤ 2^d*S.card ∧
    (∀ x ∈ S, Fintype.card Y ≤ 2^q*(P x).card) ∧
    (∀ x, z x ⬝ᵥ z x ≤ 1) ∧ -(view z S).val ≤ (h:ℝ)+1 ∧
    0 < k ∧ q+2 ≤ n ∧ a ≤ 2^n ∧ q ≤ p ∧ d+128*(1+n)*k*(h+1) ≤ p ∧
    Tests f z P k

variable [Nonempty X] [Nonempty Y]

theorem excludes (hb : Balanced (Function.swap f) (2^p) a) : ¬ Ready f p a := by
  rintro ⟨Z,_,z,P,S,d,q,n,k,h,hc,hp,hz,he,hk,hq,ha,hv,hh,ht⟩
  have hS := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hc))
  obtain ⟨T,hT,hn,hw,hu⟩ := choose_set hz hS hk he n
  have hs : Fintype.card X ≤ 2^p*T.card :=
    (chain hc hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh))
  have hr (w : Bool) := (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0 < 2) hv))).trans
      (hb.few hs w).le
  exact conflict hn hu ht (fun x hx => hp x (hT hx)) hr hq ha

def Rule (f : X → Y → Bool) (p a : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (l : I ↪ X) (e : J ↪ Y),
    let g := fun i j => f (l i) (e j)
    Ready g p a ∨ Ready (Function.swap g) p a

omit [Nonempty X] [Nonempty Y] in
theorem protocol (hr : (commMatrix f).rank ≤ r) (ha : 0 < a)
    (he : r ≤ a*4^j+1) (hh : Rule f (8*p) (2*a)) :
    detCommComplexity f ≤ Cascade.price r (8*p+3) j := by
  by_contra! hn
  obtain ⟨I,J,_,_,l,e,s,m,S,T,_,hm,hc⟩ := Cascade.witness hr he hn
  let _ := hc.left.nonempty.to_subtype
  let _ := hc.right.nonempty.to_subtype
  have hx := Cascade.uniform hc ha hm
  have hy := Cascade.uniform hc.swap ha hm
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  rw [← Nat.zero_add (8*p+3)] at hx hy
  rcases hh u v with h|h
  · exact excludes (f := fun i j => f (u i) (v j)) (hy.balance (U := T) (V := S) (q := 0) (l := p) Subset.rfl Subset.rfl
      (by simp) (by simp)) h
  exact excludes (f := fun i j => f (u j) (v i)) (hx.balance (U := S) (V := T) (q := 0) (l := p) Subset.rfl Subset.rfl
    (by simp) (by simp)) h

end LogRank.StatePick
