module

public import LogRank.BlockSpecCost

/-! Compare the full subset sum to the fourth power of its row weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}

def allowed (a u : ℝ) : Prop :=
  (a = 1 ∧ u = 1/4) ∨ (0 ≤ a ∧ a ≤ 3/4 ∧ |u| ≤ 1/2)

theorem allowed.left {a u : ℝ} (h : allowed a u) : 0 ≤ a := by
  rcases h with ⟨rfl,_⟩|h
  · exact zero_le_one
  exact h.1

theorem allowed.right {a u : ℝ} (h : allowed a u) : |u| ≤ 1/2 := by
  rcases h with ⟨_,rfl⟩|h
  · norm_num
  exact h.2.2

theorem allowed.compare {a u : ℝ} (h : allowed a u) :
    5/4 * a^4 ≤ 1 + u := by
  rcases h with ⟨rfl,rfl⟩|⟨ha,ha',hu⟩
  · norm_num
  linarith only [pow_le_pow_left₀ ha ha' 4,(abs_le.mp hu).1]

theorem full_weight {a u : Fin n → ℝ} (h : ∀ j, allowed (a j) (u j)) :
    (5/4:ℝ)^n * (∏ j, a j)^4 ≤ ∏ j, (1+u j) := by
  have hh : (∏ j, (5/4:ℝ) * a j ^ 4) ≤ ∏ j, (1 + u j) :=
    prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => (h j).compare)
  rwa [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow] at hh

theorem full_positive {a u : Fin n → ℝ} (h : ∀ j, allowed (a j) (u j)) :
    0 ≤ ∏ j, (1+u j) :=
  le_trans (by positivity) (full_weight h)

theorem full_large (hn : n = 64*m) {a u : Fin n → ℝ}
    (h : ∀ j, allowed (a j) (u j)) (ha : (1/2:ℝ)^m ≤ ∏ j, a j) :
    (2:ℝ)^(16*m) ≤ ∏ j, (1+u j) := by
  apply le_trans _ (full_weight h)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ha 4) (by positivity : (0:ℝ) ≤ (5/4:ℝ)^n))
  rw [hn,pow_mul (2:ℝ),pow_mul (5/4:ℝ),← pow_mul (1/2:ℝ),
    Nat.mul_comm m 4,pow_mul (1/2:ℝ),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem count_bound (hn : n = 64*m) (hm : 1 ≤ m) :
    1 + (n:ℝ)*2^(7*m) ≤ (2:ℝ)^(16*m) := by
  have hh : n < (2:ℕ)^(6+m) := by
    rw [hn,pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide : 0 < 64)
  have he := Nat.mul_lt_mul_of_pos_right hh (Nat.two_pow_pos (7*m))
  rw [← pow_add] at he
  have ht : n*2^(7*m) < (2:ℕ)^(16*m) :=
    he.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast (show 1+n*2^(7*m) ≤ (2:ℕ)^(16*m) by omega)

end LogRank.BlockLift
