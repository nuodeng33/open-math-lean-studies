import TraversalArithmetic.Gram
import Mathlib.Tactic.IntervalCases

namespace TraversalArithmetic

open Matrix Finset

variable {k : ℕ}

def Short (M : Matrix (Fin k) (Fin k) ℤ) : Prop :=
    ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1

def EvenRows (M : Matrix (Fin k) (Fin k) ℤ) : Prop :=
    ∀ i, ((∑ j, M i j : ℤ) : Bit) = 0

def energy (M : Matrix (Fin k) (Fin k) ℤ) (i : Fin k) : ℤ :=
    ∑ j, M i j ^ 2

def bigRows (M : Matrix (Fin k) (Fin k) ℤ) : Finset (Fin k) :=
    univ.filter (fun i => 6 < energy M i)

theorem weighted_bound {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) (i : Fin k) :
    energy M i ≤ ↑k := by
  have hx : energy M i ≤ ∑ _j : Fin k, (1:ℤ) := by
    apply sum_le_sum
    intro j _
    rcases hM i j with e|e|e <;> rw [e] <;> decide
  simpa using hx

theorem sharp_product {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) :
    M.det^2 ≤ (k : ℤ)^(bigRows M).card * 6^(k-(bigRows M).card) := by
  refine (hadamard M).trans ?_
  have h : (∏ i, energy M i) ≤
      ∏ i, if 6 < energy M i then (k:ℤ) else 6 := by
    apply prod_le_prod₀ (fun _ _ => sum_nonneg (fun j _ => sq_nonneg _))
    intro i _
    split
    · exact weighted_bound hM _
    · exact le_of_not_gt ‹_›
  rw [prod_ite,prod_const,prod_const] at h
  have hk := card_filter_add_card_filter_not (s:=(univ : Finset (Fin k)))
    (fun i => 6 < energy M i)
  rw [card_univ,Fintype.card_fin] at hk
  unfold bigRows
  rw [show k - #(univ.filter (fun i => 6 < energy M i)) =
      #(univ.filter (fun i => ¬ 6 < energy M i)) by omega]
  exact h

theorem big_odd {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) (hk : k ≤ 8)
    (he : k = 8 → EvenRows M) {i : Fin k} (hi : i ∈ bigRows M) (j : Fin k) :
    M i j = 1 ∨ M i j = -1 := by
  rcases hM i j with h|h|h
  · exact Or.inr h
  · exfalso
    have small : energy M i < ∑ _l : Fin k, (1:ℤ) := by
      apply sum_lt_sum
      · intro l _
        rcases hM i l with e|e|e <;> rw [e] <;> decide
      · exact ⟨j,mem_univ j,by simp [h]⟩
    have big := (mem_filter.mp hi).2
    have top : energy M i < (k:ℤ) := by simpa using small
    have even : (↑(energy M i) : Bit) = 0 := by
      rw [← he (by omega) i]
      unfold energy
      rw [Int.cast_sum,Int.cast_sum]
      apply sum_congr rfl
      intro l _
      rcases hM i l with e|e|e <;> rw [e] <;> decide
    rw [show energy M i = 7 by omega] at even
    exact (by decide : ((7:ℤ):Bit) ≠ 0) even
  · exact Or.inl h

theorem equal_mod_two (M : Matrix (Fin k) (Fin k) ℤ) (i : Fin k)
    (S : Finset (Fin k)) (hi : i ∉ S)
    (h : ∀ j ∈ S, ∀ l, 2 ∣ M j l + M i l) :
    (2:ℤ)^S.card ∣ M.det := by
  induction S using Finset.induction_on generalizing M with
  | empty => simp
  | @insert j S hj ih =>
    have hji : j ≠ i := by intro e; exact hi (e ▸ mem_insert_self j S)
    choose x hx using h j (mem_insert_self j S)
    let N := M.updateRow j x
    have hd : M.det = 2 * N.det := by
      rw [← M.det_updateRow_add_self hji,
        show M j + M i = (2:ℤ) • x by funext l; exact hx l,
        Matrix.det_updateRow_smul]
    have ih' : (2:ℤ)^S.card ∣ N.det := by
      apply ih N (fun e => hi (mem_insert_of_mem e))
      intro a ha l
      have hne : a ≠ j := fun h' => hj (h' ▸ ha)
      rw [show N = M.updateRow j x from rfl,Matrix.updateRow_ne hne,Matrix.updateRow_ne hji.symm]
      exact h a (mem_insert_of_mem ha) l
    rw [card_insert_of_notMem hj,pow_succ',hd]
    exact mul_dvd_mul_left _ ih'

theorem many_big {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) (hk : k ≤ 8)
    (he : k = 8 → EvenRows M) : (2:ℤ)^((bigRows M).card - 1) ∣ M.det := by
  by_cases hn : (bigRows M).Nonempty
  · obtain ⟨i,hi⟩ := hn
    rw [← card_erase_of_mem hi]
    apply equal_mod_two _ i _ (notMem_erase _ _)
    intro j hj l
    rcases big_odd hM hk he hi l with e|e <;>
      rcases big_odd hM hk he (mem_erase.mp hj).2 l with f|f <;> rw [e,f] <;> decide
  · have hempty : bigRows M = ∅ := by simpa using hn
    simp [hempty]

theorem even_determinant {M : Matrix (Fin k) (Fin k) ℤ} (hk : k = 8) (he : EvenRows M) :
    (2:ℤ) ∣ M.det := by
  let j : Fin k := ⟨0,by omega⟩
  choose x hx using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (he i)
  have eq : (fun i => ∑ l, (1:ℤ) • M i l) = (2:ℤ) • x := by
    funext i
    simp only [one_mul, Pi.smul_apply,smul_eq_mul]
    simpa using hx i
  have hd := M.det_updateCol_sum j (fun _ => (1:ℤ))
  rw [eq,Matrix.det_updateCol_smul,one_smul] at hd
  exact ⟨_,hd.symm⟩

def extra (k j : ℕ) : ℕ := max (if k=8 then 1 else 0) (j-1)

theorem many_twos {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) (hk : k ≤ 8)
    (he : k = 8 → EvenRows M) : (2:ℤ)^(extra k (bigRows M).card) ∣ M.det := by
  unfold extra
  by_cases h : (if k=8 then 1 else 0) ≤ (bigRows M).card - 1
  · rw [max_eq_right h]
    exact many_big hM hk he
  · rw [max_eq_left (le_of_not_ge h)]
    split
    · rename_i e
      rw [pow_one]
      exact even_determinant e (he e)
    · simp

theorem small_numbers (k j : ℕ) (hk : k ≤ 8) (hj : j ≤ k) :
    k^j * 6^(k-j) < (2^(extra k j) * 865)^2 := by
  interval_cases k <;> interval_cases j <;> decide


theorem eight_bound {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) (hk : k ≤ 8)
    (he : k = 8 → EvenRows M) (hd : M.det ≠ 0)
    {n : ℕ} (hn : n%2=1) (hv : (n:ℤ) ∣ M.det) : n ≤ 864 := by
  let j := (bigRows M).card
  let d := extra k j
  have hi : j ≤ k := by simpa using card_le_univ (bigRows M)
  have ht : 2^d ∣ M.det.natAbs := by
    rw [← Int.ofNat_dvd_left,Nat.cast_pow,Nat.cast_ofNat]
    exact many_twos hM hk he
  have ho : Odd n := ⟨n/2,by omega⟩
  have hc : Nat.Coprime (2^d) n := (Nat.coprime_two_left.mpr ho).pow_left d
  have hu : 2^d * n ≤ M.det.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (hc.mul_dvd_of_dvd_of_dvd ht (Int.ofNat_dvd_left.mp hv))
  have hs : M.det.natAbs^2 ≤ k^j * 6^(k-j) := by
    have h := sharp_product hM
    rw [← Int.natAbs_sq] at h
    exact_mod_cast h
  by_contra! h
  have he' : (2^d * 865)^2 ≤ M.det.natAbs^2 :=
    Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (by omega : 865 ≤ n)).trans hu) _
  exact (not_lt.mpr (he'.trans hs)) (small_numbers k j hk hi)

theorem general_bound {M : Matrix (Fin k) (Fin k) ℤ} (hM : Short M) (hd : M.det ≠ 0)
    {n : ℕ} (hv : (n:ℤ) ∣ M.det) : n^2 ≤ k^k := by
  have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (Int.ofNat_dvd_left.mp hv)
  refine (Nat.pow_le_pow_left hu 2).trans ?_
  have h : M.det^2 ≤ ∏ _i : Fin k, (k:ℤ) := (hadamard M).trans
    (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
      (fun i _ => weighted_bound hM i))
  rw [← Int.natAbs_sq,prod_const,card_univ,Fintype.card_fin] at h
  exact_mod_cast h

end TraversalArithmetic
