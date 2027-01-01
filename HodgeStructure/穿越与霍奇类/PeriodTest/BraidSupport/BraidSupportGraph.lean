import BraidSupportStencil

namespace BraidSupport

open Relation

def edge {Z : Type*} (c : Z → Z → ℚ) (u v : Z) := u ≠ v ∧ c u v ≠ 0

def Joined {Z : Type*} (c : Z → Z → ℚ) : Prop :=
  ∀ u v, ReflTransGen (edge c) u v

theorem neighbor {Z : Type*} [Nontrivial Z] {c : Z → Z → ℚ} (h : Joined c) (u : Z) :
    ∃ v, c u v ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne u
  rcases (h u v).cases_head with he | ⟨k,hk,_⟩
  · exact (hv he.symm).elim
  · exact ⟨k,hk.2⟩

variable {I J K L : Type*} [Fintype K] [Fintype L] [LinearOrder I] [LinearOrder J]
  {A : Matrix I K ℚ} {B : Matrix L J ℚ} {a : I → K → ℚ} {b : J → L → ℚ}

theorem joint (ha : ∀ i, left A a i i = 2) (hb : ∀ j, right B b j j = 2)
    (hs : Joined (left A a)) (ht : Joined (right B b)) : Joined (coeff A B a b) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  have h1 : ReflTransGen (edge (coeff A B a b)) (i,j) (k,j) := by
    apply ReflTransGen.lift (r := edge (left A a)) (p := edge (coeff A B a b)) (fun x => (x,j)) _ i k (hs i k)
    intro u v h
    refine ⟨fun e => h.1 (congrArg Prod.fst e), ?_⟩
    rw [same_col hb j h.1]
    split
    · exact h.2
    · exact neg_ne_zero.mpr h.2
  apply h1.trans
  apply ReflTransGen.lift (r := edge (right B b)) (p := edge (coeff A B a b)) (fun x => (k,x)) _ j l (ht j l)
  intro u v h
  refine ⟨fun e => h.1 (congrArg Prod.snd e), ?_⟩
  rw [same_row ha k h.1]
  split
  · exact neg_ne_zero.mpr h.2
  · exact h.2

end BraidSupport
