module

public import LogRank.EvasiveJoint

/-! Track the two speakers separately while following a path of larger children. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Subtable

theorem surviving (P : Protocol X Y) (hd : P.depth ≤ t+b) (R : Finset X) (C : Finset Y) :
    ∃ (i j : ℕ) (A : Finset X) (B : Finset Y),
      i+j = t ∧ A ⊆ R ∧ B ⊆ C ∧ R.card ≤ 2^i*A.card ∧ C.card ≤ 2^j*B.card ∧
      (commMatrix (cut P.eval A B)).rank ≤ (2^b+1)/2 := by
  induction t generalizing P R C with
  | zero =>
    have hp : Computes P.eval b := ⟨P,rfl,by rw [zero_add] at hd;exact hd⟩
    have ht : Computes (cut P.eval R C) b :=
      hp.pullInputs (Subtype.val : R → X) (Subtype.val : C → Y)
    refine ⟨0,0,R,C,rfl,Subset.rfl,Subset.rfl,by simp,by simp,?_⟩
    have h₁ := total ht
    have h₂ := rank_twice (cut P.eval R C)
    omega
  | succ t ih =>
    cases P with
    | leaf a =>
      refine ⟨t+1,0,R,C,rfl,Subset.rfl,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),by simp,?_⟩
      apply (bit_block_rank (b := a) (f := fun (_ : X) (_ : Y) => a)
        (Subtype.val : R → X) (Subtype.val : C → Y) (fun _ _ => rfl)).trans
      have hpos := Nat.two_pow_pos b
      have : a.toNat ≤ 1 := by cases a <;> decide
      omega
    | sendLeft p q =>
      rw [Protocol.depth] at hd
      obtain ⟨z,hz⟩ := majority R p
      let S := R.filter fun x => p x=z
      obtain ⟨i,j,A,B,hi,hA,hB,ha,hb,hr⟩ := ih (q z) (by cases z <;> omega) S C
      refine ⟨i+1,j,A,B,by omega,hA.trans (filter_subset _ _),hB,?_,hb,?_⟩
      · rw [pow_succ',mul_assoc]
        exact hz.trans (Nat.mul_le_mul_left _ ha)
      have h : cut (Protocol.sendLeft p q).eval A B = cut (q z).eval A B := by
        funext x y
        simp only [cut,Protocol.eval,(mem_filter.mp (hA x.property)).2]
      rwa [h]
    | sendRight p q =>
      rw [Protocol.depth] at hd
      obtain ⟨z,hz⟩ := majority C p
      let S := C.filter fun y => p y=z
      obtain ⟨i,j,A,B,hi,hA,hB,ha,hb,hr⟩ := ih (q z) (by cases z <;> omega) R S
      refine ⟨i,j+1,A,B,by omega,hA,hB.trans (filter_subset _ _),ha,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact hz.trans (Nat.mul_le_mul_left _ hb)
      have h : cut (Protocol.sendRight p q).eval A B = cut (q z).eval A B := by
        funext x y
        simp only [cut,Protocol.eval,(mem_filter.mp (hB y.property)).2]
      rwa [h]

end LogRank.Resilient
