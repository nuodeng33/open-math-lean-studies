module

public import RankCompetition.NR01.TransferTenFast
public import RankCompetition.NR01.GaleGather

/-! Each layer stores one word in every field. A field indicator
uses only the low bit of that field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

variable {v w i j n : ℕ} {x : Layer}

def Sparse (v : ℕ) := ∀ i : ℕ, get 32 v i ≤ 1

lemma bank_eq (n : ℕ) : bank n = rep 32 n := by
  rw [bank,rep,ite_eq_right (by decide : (32:ℕ) ≠ 0),Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]

lemma in_bank (h : i < n) : get 32 (bank n) i = 1 := by
  rw [bank_eq]
  exact get_rep (by decide) h

lemma out_bank (h : n ≤ i) : get 32 (bank n) i = 0 := by
  rw [bank_eq]
  exact get_eq_zero (rep_lt (by decide)) h

lemma sparse_bank (n : ℕ) : Sparse (bank n) := by
  intro i
  rcases lt_or_ge i n with h|h
  · rw [in_bank h]
  rw [out_bank h]
  omega

lemma Sparse.and_left (h : Sparse v) (w : ℕ) : Sparse (v &&& w) := by
  intro i
  rw [get_and]
  exact Nat.and_le_left.trans (h i)

lemma Sparse.and_right (h : Sparse v) (w : ℕ) : Sparse (w &&& v) := by
  rw [Nat.and_comm]
  exact h.and_left _

lemma get_xor (v w i : ℕ) : get 32 (v ^^^ w) i = (get 32 v i ^^^ get 32 w i) := by
  apply bits_eq (get_lt _ _ _) (Nat.xor_lt_two_pow (get_lt _ _ _) (get_lt _ _ _))
  intro j hj
  rw [Nat.testBit_xor,get_bit hj,get_bit hj,get_bit hj,Nat.testBit_xor]

lemma Sparse.xor (h : Sparse v) (h' : Sparse w) : Sparse (v ^^^ w) := by
  intro i
  rw [get_xor]
  exact Nat.lt_succ_iff.mp (Nat.xor_lt_two_pow (n:=1) (Nat.lt_succ_of_le (h i))
    (Nat.lt_succ_of_le (h' i)))

lemma Sparse.or (h : Sparse v) (h' : Sparse w) : Sparse (v ||| w) := by
  intro i
  rw [get_or]
  exact Nat.lt_succ_iff.mp (Nat.or_lt_two_pow (n:=1) (Nat.lt_succ_of_le (h i))
    (Nat.lt_succ_of_le (h' i)))

lemma Sparse.down (h : Sparse v) (j : ℕ) : Sparse (v >>> (32*j)) := by
  intro i
  rw [get_right]
  exact h _

lemma Sparse.spread_get (h : Sparse v) (i : ℕ) :
    get 32 (spread v) i = get 32 v i * (2^32-1) := by
  induction i generalizing v with
  | zero =>
    have h₀ := h 0
    rw [get_zero] at h₀
    rw [get_zero,get_zero,spread,Nat.mul_mod,Nat.mod_eq_of_lt
      (by decide : (2:ℕ)^32-1 < 2^32)]
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    have h₀ := h 0
    rw [get_zero] at h₀
    have he : spread v / 2^32 = spread (v / 2^32) := by
      have hh := congrArg (fun y : ℕ => y*(2^32-1)) (Nat.mod_add_div v (2^32))
      rw [add_mul,mul_assoc] at hh
      rw [spread,spread,← hh,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by omega),zero_add]
    rw [get_succ,he,get_succ]
    apply ih
    intro j
    rw [← get_succ]
    exact h _

lemma Sparse.mask_get (h : Sparse v) (a i : ℕ) :
    get 32 (a &&& spread v) i = if get 32 v i = 1 then get 32 a i else 0 := by
  rw [get_and,h.spread_get]
  rcases (h i).eq_or_lt with he|he
  · rw [he,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (get_lt _ _ _),ite_eq_left rfl]
  rw [show get 32 v i = 0 by omega,zero_mul,Nat.and_zero,ite_eq_right (by decide)]
end RankCompetition.NR01.Odd.Ten.Fast
