module

public import RankCompetition.NR01.TransferParity

/-! A parity-sensitive bound adapted to branching on closed neighborhoods.
Costs are multiplied by three so all inequalities are integral. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RankCompetition.NR01.Transfer

def budget (n : ℕ) := (if n%2=0 then 3 else 4) * 2^(n/2)

lemma budget_add_two (n : ℕ) : budget (n+2) = 2*budget n := by
  unfold budget
  rw [show (n+2)/2=n/2+1 by omega,show (n+2)%2=n%2 by omega,pow_succ]
  ring

lemma budget_consecutive (n : ℕ) :
    4*budget n ≤ 3*budget (n+1) ∧ 2*budget (n+1) ≤ 3*budget n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · have ht : (n+1)%2=1 := by omega
    have hu : (n+1)/2 = n/2 := by omega
    simp only [budget,ht,hu,he]
    norm_num
    omega
  have ht : (n+1)%2=0 := by omega
  have hu : (n+1)/2 = n/2+1 := by omega
  simp only [budget,ht,hu,he,pow_succ]
  norm_num
  omega

lemma budget_mono : Monotone budget := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (budget_consecutive n).1
  omega

lemma budget_branch_add (n d : ℕ) (h : d ≠ 3) : d*budget n ≤ budget (n+d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases le_or_gt d 3 with hd | hd
    · interval_cases d
      · simp
      · rw [one_mul]
        exact budget_mono (by omega)
      · exact (budget_add_two _).ge
      · contradiction
    by_cases he : d = 5
    · subst d
      rw [show n+5=n+1+2+2 by omega, budget_add_two, budget_add_two]
      have ht := (budget_consecutive n).1
      omega
    have hu := ih (d-2) (by omega) (by omega)
    rw [show n+d=n+(d-2)+2 by omega,budget_add_two]
    exact le_trans (Nat.mul_le_mul_right (budget n) (show d ≤ 2*(d-2) by omega))
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hu)

lemma budget_branch {n d : ℕ} (hd : d ≤ n) (h : d ≠ 3) :
    d*budget (n-d) ≤ budget n := by
  simpa only [Nat.sub_add_cancel hd] using budget_branch_add (n-d) d h

lemma budget_three {n : ℕ} (hn : 4 ≤ n) :
    2*budget (n-3) + budget (n-4) ≤ budget n := by
  have he := (budget_consecutive (n-4)).2
  rw [show n-4+1=n-3 by omega] at he
  have hu : budget n = 4*budget (n-4) := by
    calc
      _ = budget (n-4+2+2) := by rw [show n-4+2+2=n by omega]
      _ = _ := by rw [budget_add_two,budget_add_two];ring
  omega

lemma budget_sq (n : ℕ) : budget n ^ 2 = (if n%2=0 then 9 else 8) * 2^n := by
  unfold budget
  rw [mul_pow, ← pow_mul]
  split
  next h =>
    rw [show n/2*2=n by omega]
    norm_num
  next h =>
    rw [show n/2*2=n-1 by omega]
    have he : 2^(n-1)*2=2^n := by rw [← pow_succ,show n-1+1=n by omega]
    omega

lemma budget_limit {n m : ℕ} (h : 3*m ≤ budget n) : m^2 ≤ 2^n := by
  have e := Nat.pow_le_pow_left h 2
  rw [budget_sq,mul_pow] at e
  split at e <;> omega

end RankCompetition.NR01.Transfer
