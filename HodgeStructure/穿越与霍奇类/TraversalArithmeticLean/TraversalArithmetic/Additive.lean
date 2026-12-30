import TraversalArithmetic.Unpaired
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace TraversalArithmetic

open Finset

variable {I G : Type*} [AddCommGroup G] [DecidableEq G]

theorem power_constant (A : Finset I) (ha : 0 < A.card) (e : Bit) :
    (∑ _J ∈ A.powerset, e) = 0 := by
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
      show (2 : Bit) = 0 by decide,zero_pow ha.ne',zero_mul]

def supportHit (s : I → G) (x : G) (J : Finset I) : Bit :=
  if x = ∑ j ∈ J, s j then 1 else 0

variable [DecidableEq I]

theorem difference (s : I → G) (x : G) (i : I) (v : G → Bit)
    (hv : ∀ y, v y + v (y - s i) = 1 + (if y=0 then 1 else 0))
    (A : Finset I) (ha : 1 < A.card) (hi : i ∈ A) :
    ∑ J ∈ A.powerset, v (x - ∑ j ∈ J, s j) =
    ∑ J ∈ A.powerset, (if i ∉ J then supportHit s x J else 0) := by
  have hm : 0 < (A.erase i).card := by rw [card_erase_of_mem hi]; omega
  conv_lhs => rw [← insert_erase hi, sum_powerset_insert (notMem_erase i A)]
  conv_rhs => rw [← insert_erase hi, sum_powerset_insert (notMem_erase i A)]
  rw [← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ J ∈ (A.erase i).powerset, (1 + supportHit s x J) := by
      apply sum_congr rfl
      intro J hJ
      have hnot : i ∉ J := fun h => notMem_erase i A (mem_powerset.mp hJ h)
      rw [sum_insert hnot,add_comm (s i),← sub_sub,hv]
      simp [supportHit,sub_eq_zero]
    _ = _ := by
      rw [sum_add_distrib,power_constant _ hm,zero_add]
      apply sum_congr rfl
      intro J hJ
      have hnot : i ∉ J := fun h => notMem_erase i A (mem_powerset.mp hJ h)
      simp [hnot]

theorem missing_sum [Fintype I] (J : Finset I) (b : Bit) :
    (∑ i, if i ∉ J then b else 0) = (↑(Fintype.card I) - ↑J.card) * b := by
  rw [← sum_filter,filter_notMem_eq_sdiff,sum_const,nsmul_eq_mul,
    card_sdiff_of_subset (subset_univ J),card_univ,Nat.cast_sub (card_le_univ J)]

theorem bit_balance (a b e : Bit) :
    (a - b) - e = if b = a + e + 1 then 1 else 0 := by
  revert a b e
  decide

theorem bit_affine (e : Bit) (x : G) :
    (if x=0 then 0 else e) = e + e * (if x=0 then 1 else 0) := by
  by_cases h : x=0 <;> simp [h]

variable [Fintype I]

theorem residue_filter (s : I → G) (v : I → G → Bit) (n : 1 < Fintype.card I)
    (hv : ∀ i y, v i y + v i (y - s i) = 1 + (if y=0 then 1 else 0))
    (e : Bit) (he : ∀ y, ∑ i, v i y = if y=0 then 0 else e)
    (x : G) :
    (∑ J ∈ (univ : Finset I).powerset,
      if (J.card : Bit) = ↑(Fintype.card I) + e + 1 then supportHit s x J else 0) = 0 := by
  have hu : 1 < (univ : Finset I).card := by rwa [card_univ]
  have hw := sum_congr (s₁ := (univ : Finset I)) rfl
    (fun i _ => difference s x i (v i) (hv i) univ hu (mem_univ i))
  rw [sum_comm, sum_comm (s := (univ : Finset I))] at hw
  simp_rw [he,bit_affine,missing_sum] at hw
  rw [sum_add_distrib,power_constant _ (by omega), zero_add] at hw
  have hz := sub_eq_zero.mpr hw.symm
  rw [← sum_sub_distrib] at hz
  refine Eq.trans (sum_congr rfl ?_) hz
  intro J _
  unfold supportHit
  simp only [sub_eq_zero]
  rw [← sub_mul,bit_balance]
  split <;> simp

def Repeated (s : I → G) (d : Bit) : Prop :=
  ∀ A : Finset I, (A.card : Bit) = d → ∃ B : Finset I, B ≠ A ∧
    (B.card : Bit) = d ∧ (∑ i ∈ B, s i) = ∑ i ∈ A, s i

theorem partner (s : I → G) (v : I → G → Bit) (n : 1 < Fintype.card I)
    (hv : ∀ i y, v i y + v i (y - s i) = 1 + (if y=0 then 1 else 0))
    (e : Bit) (he : ∀ y, ∑ i, v i y = if y=0 then 0 else e) :
    Repeated s (↑(Fintype.card I)+e+1) := by
  intro A ha
  have hh := residue_filter s v n hv e he (∑ i ∈ A, s i)
  by_contra! bad
  rw [sum_eq_single_of_mem A (mem_powerset.mpr (subset_univ _))] at hh
  · simp [ha,supportHit] at hh
  · intro J _ hJ
    split
    · rename_i hj
      exact ite_eq_right (Ne.symm (bad J hJ hj))
    · rfl

end TraversalArithmetic
