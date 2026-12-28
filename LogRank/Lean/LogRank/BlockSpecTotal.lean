module

public import LogRank.BlockSpecRow

/-! Global alternatives according to whether one row has substantial weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ} {a u : Fin n → Fin n → ℝ}

theorem budget_total (hn : n = 64*m) (h : ∀ i j, allowed (a i j) (u i j)) :
    (∑ i, ∏ j, (1 + u i j)) ≤ (∑ i, retained (u i)) + (n:ℝ)*2^(7*m) := by
  have he := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
    retained_lower hn (u i) (fun j => (h i j).right)
  rwa [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he

theorem total_lower (hn : n = 64*m) (hm : 1 ≤ m)
    (h : ∀ i j, allowed (a i j) (u i j)) :
    -(2:ℝ)^(16*m) ≤ ∑ i, retained (u i) := by
  have h₁ : 0 ≤ ∑ i, ∏ j, (1+u i j) := sum_nonneg fun i _ => full_positive (h i)
  linarith only [h₁,budget_total hn h,count_bound hn hm]

theorem total_large (hn : n = 64*m) (hm : 1 ≤ m)
    (h : ∀ i j, allowed (a i j) (u i j)) (i : Fin n)
    (ha : (1/2:ℝ)^m ≤ ∏ j, a i j) :
    1 ≤ ∑ i, retained (u i) := by
  have hi : (∏ j, (1 + u i j)) ≤ ∑ i, ∏ j, (1 + u i j) :=
    single_le_sum (fun r _ => full_positive (h r)) (mem_univ i)
  linarith only [hi,full_large hn (h i) ha,budget_total hn h,count_bound hn hm]

theorem weight_small (hn : n = 64*m) (hm : 1 ≤ m)
    (h : ∀ i j, allowed (a i j) (u i j))
    (ha : ∀ i, (∏ j, a i j) ≤ (1/2:ℝ)^m) :
    (2:ℝ)^(m*m) * (∏ i, ∏ j, a i j) * 2^(16*m) ≤ 1 := by
  have ht : m*m + 16*m ≤ m*n := by
    rw [hn,mul_left_comm m 64 m]
    have := Nat.le_mul_of_pos_right m hm
    omega
  have h₁ : (∏ i, ∏ j, a i j) ≤ ∏ _ : Fin n, (1/2:ℝ)^m :=
    prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => (h i j).left) (fun i _ => ha i)
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul] at h₁
  rw [mul_comm ((2:ℝ)^(m*m)),mul_assoc,← pow_add]
  exact (mul_le_mul h₁ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)
    (by positivity) (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)

end LogRank.BlockLift
