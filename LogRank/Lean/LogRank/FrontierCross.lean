module

public import LogRank.FrontierBudget

/-! Follow large children until b bits remain and bound the sum of the two full strip ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] {f : X → Y → Bool}

theorem cross (hs : Savings f n) (hb : 0 < b) (hu : b ≤ n)
    (x : Fin (2^n) → X) (y : Fin (2^n) → Y) :
    ∃ A B : Finset (Fin (2^n)), 2^n*2^b ≤ A.card*B.card ∧
      2*(rowRank (commMatrix f) x A+rowRank (commMatrix (Function.swap f)) y B) ≤
        2*(commMatrix f).rank+2^b := by
  obtain ⟨P,he,hd⟩ := hs x y
  obtain ⟨A,B,_,_,ha,hg⟩ := Evasive.prefix_area P
    (by omega : P.depth ≤ (n-b)+b) univ univ
  rw [card_univ,Fintype.card_fin] at ha
  rw [he] at hg
  refine ⟨A,B,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n-b))
    rwa [mul_left_comm,← pow_add,Nat.sub_add_cancel hu]
  let F := Subtable.cut (fun i j => f (x i) (y j)) A B
  have ht := Evasive.get_rows (commMatrix f) x y A B
  change rowRank (commMatrix f) x A + rowRank (commMatrix (Function.swap f)) y B ≤
    (commMatrix f).rank + (commMatrix F).rank at ht
  have he' := Evasive.rank_twice F
  change Evasive.colors F ≤ _ at hg
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [pow_succ] at hg ⊢
  omega

end LogRank.Frontier
