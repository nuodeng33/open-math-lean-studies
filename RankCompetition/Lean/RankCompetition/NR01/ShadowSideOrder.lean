module

public import RankCompetition.NR01.ShadowAxis

/-!
# An identity for two consecutive rows and columns
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Real

variable [NeZero n] {i j : Fin n}

theorem cyclic_step (hn : 3 ≤ n) (i : Fin n) : i ≠ i+1 ∧ i ≠ i+1+1 := by
  have hone : (1 : Fin n).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hi : (i+1).val = (i.val + 1) % n := by rw [Fin.val_add,hone]
  have hi' : (i+1+1).val = ((i+1).val + 1) % n := by rw [Fin.val_add,hone]
  have aux (j : Fin n) : (j.val + 1) % n = j.val + 1 ∨ (j.val + 1) % n = 0 ∧ j.val + 1 = n := by
    by_cases h : j.val + 1 < n
    · exact Or.inl (Nat.mod_eq_of_lt h)
    rw [show j.val + 1 = n by omega,Nat.mod_self]
    omega
  have := aux i
  have := aux (i+1)
  omega

theorem column_change (i : Fin n) (s : ℝ) :
    cos (ray (i+1) - s) = cos (ray i + 2 * theta n - s) := by
  rw [← succ_eq]
  unfold Pair.succIndex
  split
  · unfold ray
    push_cast
    congr 1
    ring
  rename_i h
  have he : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val+1 = n by omega)
  have ht : ray i + 2 * theta n = 2 * π := by
    unfold ray
    rw [show 2 * (i.val : ℝ) * theta n + 2 * theta n =
      2 * ((i.val : ℝ)+1) * theta n by ring,he,mul_assoc,full_turn (by omega)]
  rw [ht,cos_two_pi_sub]
  simp [ray]

omit [NeZero n] in
theorem angle_slack (i j : Fin n) :
    slack n i j = cos (theta n) - cos (ray j - (ray i + theta n)) := by
  rw [← cos_neg (ray j - _)]
  unfold slack entry ray
  push_cast
  congr 2
  ring

theorem step_slack (i j : Fin n) :
    slack n i (j+1) = cos (theta n) - cos ((ray j - (ray i + theta n)) + 2*theta n) ∧
    slack n (i+1) j = cos (theta n) - cos ((ray j - (ray i + theta n)) - 2*theta n) ∧
    slack n (i+1) (j+1) = slack n i j := by
  simp only [angle_slack]
  refine ⟨?_,?_,?_⟩
  · rw [column_change]
    congr 2
    ring
  · rw [← cos_neg (ray j - _),
      show -(ray j - (ray (i+1) + theta n)) = ray (i+1) - (ray j-theta n) by ring,
      column_change,← cos_neg (ray j - (ray i + theta n) - 2 * theta n)]
    congr 2
    ring
  rw [column_change,← cos_neg (ray j+_ - _),
    show -(ray j + 2 * theta n - (ray (i+1) + theta n)) = ray (i+1) - (ray j+theta n) by ring,
    column_change,← cos_neg (ray j - (ray i + theta n))]
  congr 2
  ring

omit [NeZero n] in
private theorem cosine_minor (d t : ℝ) :
    (cos t - cos (d + 2*t)) * (cos t - cos (d - 2*t)) +
      (cos t - cos (3*t)) * (cos t - cos d) = (cos t - cos d)^2 := by
  rw [cos_add,cos_sub,cos_two_mul,sin_two_mul,cos_three_mul]
  linear_combination 4 * cos t ^ 2 * (cos t ^ 2 - 1) * (sin_sq_add_cos_sq d) -
    4 * cos t ^ 2 * sin d ^ 2 * (sin_sq_add_cos_sq t)

theorem side_minor (i j : Fin n) :
    slack n i (j+1) * slack n (i+1) j + slack n (i+1) i * slack n i j =
      (slack n i j)^2 := by
  have he : slack n (i+1) i = cos (theta n) - cos (3*theta n) := by
    rw [(step_slack i i).2.1,
      show ray i - (ray i + theta n) - 2*theta n = -(3*theta n) by ring,cos_neg]
  rw [(step_slack i j).1,(step_slack i j).2.1,he,angle_slack i j]
  exact cosine_minor _ _

theorem order_pair (hn : 3 ≤ n) (i j : Fin n) :
    slack n i (j+1) * slack n (i+1) j ≤ slack n (i+1) (j+1) * slack n i j := by
  rw [(step_slack i j).2.2,← sq,← side_minor]
  exact le_add_of_nonneg_right (mul_nonneg ((upper n hn).nonneg _ _) ((upper n hn).nonneg _ _))

end RankCompetition.NR01.Odd.Cubic
