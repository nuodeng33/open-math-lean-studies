module

public import RankCompetition.NR01.TransferNineCode
public import RankCompetition.NR01.TransferNineKernel

/-! Permutation of a positive support is the corresponding
permutation of binary digits in its integer encoding. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

def rearrange (p : ℕ → ℕ) (a : ℕ) :=
  (List.range 9).foldr (fun i y => if a.testBit i then 2^(p i) ||| y else y) 0

lemma rearrange_test (p : ℕ → ℕ) (a j : ℕ) :
    (rearrange p a).testBit j = true ↔ ∃ i < 9, a.testBit i = true ∧ p i = j := by
  have h (L : List ℕ) :
      (L.foldr (fun i y => if a.testBit i then 2^(p i) ||| y else y) 0 : ℕ).testBit j = true ↔
        ∃ i ∈ L, a.testBit i = true ∧ p i = j := by
    induction L with
    | nil => simp
    | cons b L ih =>
      cases ht : a.testBit b <;> simp [ht,ih,Nat.testBit_or,Nat.testBit_two_pow]
  simpa only [rearrange,List.mem_range] using h (List.range 9)

lemma code_at (S : Finset Label) (j : ℕ) :
    (code S).testBit j = true ↔ ∃ i ∈ S, i.val = j := by
  rw [code,test_pack,mem_image]

def action (p : Equiv.Perm Label) (i : ℕ) :=
  if h : i < 9 then (p ⟨i,h⟩).val else 0

lemma rearrange_code (p : Equiv.Perm Label) (S : Finset Label) :
    rearrange (action p) (code S) = code (S.image p) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [rearrange_test,code_at]
  constructor
  · rintro ⟨i,hi,h,hj⟩
    obtain ⟨k,hk,rfl⟩ := (code_at S i).mp h
    exact ⟨p k,mem_image_of_mem _ hk,by simpa [action] using hj⟩
  rintro ⟨k,hk,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  exact ⟨i.val,i.isLt,(test_code _ _).mpr hi,by simp [action]⟩

lemma code_intersection (A B : Finset Label) :
    code (A ∩ B) = code A &&& code B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,code_at,code_at,code_at]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,rfl⟩,i,(mem_inter.mp hi).2,rfl⟩
  rintro ⟨⟨i,hi,rfl⟩,k,hk,he⟩
  exact ⟨i,mem_inter.mpr ⟨hi,Fin.ext he ▸ hk⟩,rfl⟩

lemma code_disjoint (A B : Finset Label) :
    code A &&& code B = 0 ↔ Disjoint A B := by
  rw [← code_intersection,← code_empty (n := 9),code_inj.eq_iff,disjoint_iff_inter_eq_empty]

lemma code_single (A B : Finset Label) (k : Label) :
    code A &&& code B = 2^k.val ↔ A ∩ B = {k} := by
  have he : code ({k}:Finset Label) = 2^k.val := by
    change code (insert k ∅) = _
    rw [code_insert,code_empty,Nat.or_zero]
  rw [← code_intersection,← he,code_inj.eq_iff]

end RankCompetition.NR01.Odd.Nine
