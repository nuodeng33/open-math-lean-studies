module

public import LogRank.JointAddressSeparation

/-! A single original restriction has both colors on all sufficiently large rectangles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open JointSelect Abundant

variable {f : X → Y → Bool} {S : Finset X} {T : Finset Y}

private theorem find_cell {U : Finset X} {V : Finset Y} {w : Bool}
    (h : 0 < Positive.misses f U V (!w)) :
    ∃ x ∈ U, ∃ y ∈ V, f x y = w := by
  by_contra! he
  have ht : (0:ℝ) < Positive.misses f U V (!w) := by exact_mod_cast h
  rw [Positive.miss_total] at ht
  have hi : (∑ x ∈ U, ∑ y ∈ V, if f x y = (!w) then (0:ℝ) else 1) = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    have hl := he x hx y hy
    cases w <;> cases h' : f x y <;> simp_all
  exact ht.ne' hi

theorem mixed_block (hc : Spread f S T b k) (hs : S.Nonempty) (ht : T.Nonempty) :
    Mixed (block f S T) b := by
  intro U V hU hV w
  rw [Fintype.card_coe] at hU hV
  have hu := Nat.pos_of_mul_pos_left (hs.card_pos.trans_le hU)
  have hv := Nat.pos_of_mul_pos_left (ht.card_pos.trans_le hV)
  have h := hc (ambient U) (Sparse.ambient_subset U) (ambient V) (Sparse.ambient_subset V)
    (by rwa [stable_ambient_card]) (by rwa [stable_ambient_card]) (!w)
  rw [SignTest.miss_ambient,stable_ambient_card,stable_ambient_card] at h
  exact find_cell (Nat.pos_of_mul_pos_left ((Nat.mul_pos hu hv).trans_le h))

theorem restriction [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ r)
    (hd : (height r+1)*(b+4+height r)+3 < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), Mixed (fun i j => f (l i) (e j)) b := by
  have he : r ≤ (r+1)*4^0+1 := by simp; omega
  have hh : Cascade.price r b 0 < detCommComplexity f := by simpa [Cascade.price] using hd
  obtain ⟨I,J,_,_,l,e,s,m,S,T,_,hm,hc⟩ := Cascade.witness hr he hh
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  exact ⟨↥S,↥T,inferInstance,inferInstance,hc.left.nonempty.to_subtype,
    hc.right.nonempty.to_subtype,u,v,
    mixed_block (Cascade.uniform hc (Nat.succ_pos r) hm) hc.left.nonempty hc.right.nonempty⟩

end LogRank.JointAddress
