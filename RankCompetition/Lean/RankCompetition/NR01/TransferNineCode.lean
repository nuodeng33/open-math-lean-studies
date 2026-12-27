module

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-! Encode finite sets and finite sign vectors as binary
integers. Every lookup below follows from membership
in a sorted list of indices. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

def pack (s : Finset ℕ) : ℕ := (s.sort.map (fun i => 2^i)).sum

lemma test_pack (s : Finset ℕ) (i : ℕ) : (pack s).testBit i = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices,pack,Nat.bitIndices_sum_map_two_pow s.sortedLT_sort,mem_sort]

lemma pack_inj : Function.Injective pack := by
  intro s t h
  ext i
  rw [← test_pack,← test_pack,h]

lemma pack_insert (i : ℕ) (s : Finset ℕ) : pack (insert i s) = 2^i ||| pack s := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,test_pack,test_pack,mem_insert]
  exact or_congr eq_comm Iff.rfl

lemma pack_small {s : Finset ℕ} {N : ℕ} (h : ∀ i ∈ s, i < N) : pack s < 2^N := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show pack ∅ = 0 by simp [pack]]
    positivity
  | @insert i s _ ih =>
    rw [pack_insert]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h i (mem_insert_self _ _)))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable {m n : ℕ}

def code (s : Finset (Fin n)) : ℕ := pack (s.image Fin.val)

lemma test_code (s : Finset (Fin n)) (i : Fin n) : (code s).testBit i.val = true ↔ i ∈ s := by
  rw [code,test_pack]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact (Fin.ext he) ▸ hj
  exact mem_image_of_mem _

lemma code_lt (s : Finset (Fin n)) : code s < 2^n := by
  apply pack_small
  intro k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  exact i.isLt

lemma code_inj : Function.Injective (code (n := n)) :=
  pack_inj.comp (image_injective Fin.val_injective)

lemma code_insert (i : Fin n) (s : Finset (Fin n)) :
    code (insert i s) = 2^i.val ||| code s := by
  rw [code,code,image_insert,pack_insert]

lemma code_empty : code (∅ : Finset (Fin n)) = 0 := by simp [code,pack]

def bits (n a : ℕ) (i : Fin n) := a.testBit i.val

lemma bits_complete (s : Fin n → Bool) : ∃ a, a < 2^n ∧ s = bits n a := by
  let S := univ.filter fun i => s i
  refine ⟨code S,code_lt _,?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [bits,test_code,S]

end RankCompetition.NR01.Odd.Nine
