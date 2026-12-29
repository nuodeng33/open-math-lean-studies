module

public import LogRank.EvasiveSides

/-! A large rectangle must have at least the critical dyadic size on one side and at least the full rank on the other. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


theorem dimensions {s u v : ℕ} (hs : s ≤ r) (hr : r < 2*s) (hm : 2*r ≤ m+1)
    (hu : u ≤ m) (hv : v ≤ m) (ha : m*s ≤ u*v) :
    (s ≤ u ∧ r ≤ v) ∨ (r ≤ u ∧ s ≤ v) := by
  have hp : 0 < m := by omega
  have hx : s ≤ u := Nat.le_of_mul_le_mul_left
    (ha.trans (by rw [mul_comm u];exact Nat.mul_le_mul_right u hv)) hp
  have hy : s ≤ v := Nat.le_of_mul_le_mul_left (ha.trans (Nat.mul_le_mul_right v hu)) hp
  have hq : r*r ≤ m*s := by
    nlinarith only [Nat.mul_le_mul_right r (show r+1 ≤ 2*s from hr),
      Nat.mul_le_mul_right s hm,hs]
  rcases le_or_gt r u with h|h
  · exact Or.inr ⟨h,hy⟩
  exact Or.inl ⟨hx,Nat.le_of_mul_le_mul_left
    (hq.trans (ha.trans (Nat.mul_le_mul_right v h.le))) (by omega : 0 < r)⟩

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem rectangle {a : Fin m → X} {e : Fin m → Y} {s : ℕ}
    (hr : (commMatrix f).rank = r) (ha : Wide f r 8 a)
    (he : Wide (Function.swap f) r 8 e) (hs : 0 < s) (h₁ : s ≤ r) (h₂ : r < 2*s)
    (hm : 2*r ≤ m+1) (A B : Finset (Fin m)) (h : m*s ≤ A.card*B.card) :
    s < 2*(commMatrix (Subtable.cut (fun i j => f (a i) (e j)) A B)).rank := by
  have hu := (card_le_univ A).trans_eq (Fintype.card_fin _)
  have hv := (card_le_univ B).trans_eq (Fintype.card_fin _)
  rcases dimensions h₁ h₂ hm hu hv h with ⟨hx,hy⟩|⟨hx,hy⟩
  · have ht := cross hr ha he hs h₁ hx hy
    omega
  have ht := cross (f := Function.swap f) ((swap_rank f).trans hr) he ha hs h₁ hy hx
  let F := Subtable.cut (fun i j => f (a i) (e j)) A B
  change 8*s < 8*(bitMatrix (Function.swap F)).rank+s+r at ht
  rw [swap_rank F] at ht
  change s < 2*(bitMatrix F).rank
  omega

end LogRank.Evasive
