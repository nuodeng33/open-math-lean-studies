import Mathlib.Data.Nat.Choose.Factorization

namespace FermatPrice

open Finset

variable {ι : Type*} [Fintype ι] {s : ℕ} {n : ι → ℕ}

theorem floor_bound (mass : ∑ i, n i = s) {h : ℕ} (hh : 0 < h) :
    (∑ i, n i / h) ≤ s / h := by
  rw [Nat.le_div_iff_mul_le hh, sum_mul, ← mass]
  exact sum_le_sum (fun i _ => Nat.div_mul_le_self (n i) h)

theorem shells (mass : ∑ i, n i = s) {D p k : ℕ}
    (ds : D ≤ s) (pp : p.Prime) (pk : p^k ≤ D)
    (strict : ∀ h > 0, 1 ≤ s / h → s / h < D → (∑ i, n i / h) < s / h) :
    k + (∏ i, (n i).factorial).factorization p ≤ s.factorial.factorization p := by
  let b := (Nat.log p s).succ
  let f := fun j => ∑ i, n i / p ^ j
  let g := fun j => s / p ^ j - f j
  have sb : s < p ^ b := Nat.lt_pow_succ_log_self pp.one_lt _
  have kb : k < b := Nat.lt_succ_of_le (Nat.le_log_of_pow_le pp.one_lt (pk.trans ds))
  have sp : s ≠ 0 := Nat.ne_of_gt ((pow_pos pp.pos k).trans_le (pk.trans ds))
  have sub : Ico (b-k) b ⊆ Ico 1 b := by
    intro j hj
    rw [mem_Ico] at hj ⊢
    omega

  have pos : ∀ j ∈ Ico (b-k) b, 1 ≤ g j := by
    intro j hj
    rw [mem_Ico] at hj
    have pj : 0 < p ^ j := pow_pos pp.pos j
    have lo : 1 ≤ s / p ^ j := by
      rw [Nat.le_div_iff_mul_le pj,one_mul]
      exact (Nat.pow_le_pow_right pp.pos (Nat.le_of_lt_succ hj.2)).trans
        (Nat.pow_log_le_self p sp)
    have hi : s / p ^ j < D := by
      rw [Nat.div_lt_iff_lt_mul pj]
      have h : b ≤ k+j := by omega
      have h' := sb.trans_le (Nat.pow_le_pow_right pp.pos h)
      rw [pow_add] at h'
      exact h'.trans_le (Nat.mul_le_mul_right _ pk)
    have d := strict (p^j) pj lo hi
    dsimp [g,f]
    omega
  have leg : (∏ i, (n i).factorial).factorization p = ∑ j ∈ Ico 1 b, f j := by
    rw [Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (n i))]
    unfold f
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have ne : n i ≤ s := mass ▸ single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) hi
    exact Nat.factorization_factorial pp (Nat.lt_succ_of_le (Nat.log_mono_right ne))
  rw [leg, Nat.factorization_factorial pp (show Nat.log p s < b from Nat.lt_succ_self _)]
  have ge : k ≤ ∑ j ∈ Ico 1 b, g j := by
    calc
      k = ∑ _j ∈ Ico (b-k) b, (1:ℕ) := by simp only [sum_const, smul_eq_mul,
                                                      mul_one, Nat.card_Ico]; omega
      _ ≤ _ := (sum_le_sum pos).trans (sum_le_sum_of_subset sub)
  refine (Nat.add_le_add_right ge _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  exact le_of_eq (Nat.sub_add_cancel (floor_bound mass (pow_pos pp.pos j)))

theorem priced (mass : ∑ i, n i = s) {D p k e N : ℕ}
    (ds : D ≤ s) (pp : p.Prime) (pk : p^k ≤ D) (ep : e < p)
    (amount : s.factorial = N * e.factorial * ∏ i, (n i).factorial)
    (strict : ∀ h > 0, 1 ≤ s / h → s / h < D → (∑ i, n i / h) < s / h) :
    p^k ∣ N := by
  have h := shells mass ds pp pk strict
  have hn : N ≠ 0 := by
    intro z
    apply Nat.factorial_ne_zero s
    simp [amount,z]
  have hf : e.factorial ≠ 0 := e.factorial_ne_zero
  have hg : ∏ i, (n i).factorial ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => (n i).factorial_ne_zero)
  rw [amount, Nat.factorization_mul (mul_ne_zero hn hf) hg,
      Nat.factorization_mul hn hf, add_apply,add_apply,
      Nat.factorization_factorial_eq_zero_of_lt ep,add_zero] at h
  exact (pp.pow_dvd_iff_le_factorization hn).mpr (Nat.le_of_add_le_add_right h)

end FermatPrice
