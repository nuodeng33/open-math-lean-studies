module

public import LogRank.EvasiveDepth

/-! Follow a larger child until the remaining subtree fits in a specified budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Subtable

theorem majority (A : Finset X) (p : X → Bool) :
    ∃ b, A.card ≤ 2*(A.filter fun x => p x = b).card := by
  have hh := card_filter_add_card_filter_not (s := A) (fun x => p x = true)
  simp only [Bool.not_eq_true] at hh
  by_cases h : A.card ≤ 2*(A.filter fun x => p x = true).card
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

theorem prefix_area (P : Protocol X Y) (hd : P.depth ≤ k+b) (R : Finset X) (C : Finset Y) :
    ∃ (A : Finset X) (B : Finset Y), A ⊆ R ∧ B ⊆ C ∧
      R.card*C.card ≤ 2^k * (A.card*B.card) ∧ colors (cut P.eval A B) ≤ 2^b := by
  induction k generalizing P R C with
  | zero =>
    rw [zero_add] at hd
    refine ⟨R,C,Subset.rfl,Subset.rfl,by simp,?_⟩
    have hc : Computes P.eval b := ⟨P,rfl,hd⟩
    exact total (hc.pullInputs (Subtype.val : R → X) (Subtype.val : C → Y))
  | succ k ih =>
    cases P with
    | leaf a =>
      refine ⟨R,C,Subset.rfl,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),?_⟩
      exact (constant (X := R) (Y := C) a).trans (Nat.two_pow_pos _)
    | sendLeft p q =>
      rw [Protocol.depth] at hd
      obtain ⟨t,ht⟩ := majority R p
      obtain ⟨A,B,ha,hb,he,hg⟩ := ih (q t) (by cases t <;> omega) (R.filter fun x => p x=t) C
      refine ⟨A,B,ha.trans (filter_subset _ _),hb,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact (Nat.mul_le_mul_right _ ht).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left 2 he)
      have h : cut (Protocol.sendLeft p q).eval A B = cut (q t).eval A B := by
        funext x y
        simp only [cut,Protocol.eval,(mem_filter.mp (ha x.property)).2]
      rwa [h]
    | sendRight p q =>
      rw [Protocol.depth] at hd
      obtain ⟨t,ht⟩ := majority C p
      obtain ⟨A,B,ha,hb,he,hg⟩ := ih (q t) (by cases t <;> omega) R (C.filter fun y => p y=t)
      refine ⟨A,B,ha,hb.trans (filter_subset _ _),?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact (Nat.mul_le_mul_left _ ht).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left 2 he)
      have h : cut (Protocol.sendRight p q).eval A B = cut (q t).eval A B := by
        funext x y
        simp only [cut,Protocol.eval,(mem_filter.mp (hb y.property)).2]
      rwa [h]

end LogRank.Evasive
