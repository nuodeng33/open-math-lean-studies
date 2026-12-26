module

public import RankCompetition.NR01.ShadowCircularGrid

/-!
# Three-row identities and the angular limits on a support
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

variable [NeZero n] {a b e : Fin n}

theorem trace_slack (a i : Fin n) :
    slack n a i + slack n (a+1+1) i - 2*cos (2*theta n)*slack n (a+1) i =
      2*cos (theta n)*(1-cos (2*theta n)) := by
  have ha : slack n a i =
      cos (theta n) - cos ((ray i - (ray (a+1)+theta n)) + 2*theta n) := by
    rw [← (step_slack (a+1) i).1,(step_slack _ _).2.2]
  rw [ha,(step_slack (a+1) i).2.1,angle_slack (a+1) i,cos_add,
    cos_sub (ray i - (ray (a+1) + theta n)) (2*theta n)]
  ring

omit [NeZero n] in
theorem trace_pos (hn : 3 ≤ n) : 0 < 2*cos (theta n)*(1-cos (2*theta n)) := by
  have ht := positive_step (n := n) (by omega)
  have hl := theta_lt hn
  have he := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
    (show 2*theta n ≤ π by linarith) (by linarith)
  rw [cos_zero] at he
  exact mul_pos (mul_pos two_pos (Gon.cos_pos hn)) (sub_pos.mpr he)

theorem first_half (hn : 3 ≤ n) (h : slack n e (a+1) ≤ slack n e a) :
    2*(e-a).val ≤ n := by
  rw [← sub_nonneg,side_diff] at h
  by_contra! he
  have h1 : (n:ℝ) < 2*(e-a).val := by exact_mod_cast he
  have h2 : ((e-a).val:ℝ) < n := by exact_mod_cast (e-a).isLt
  have ht := positive_step (n := n) (by omega)
  have hpi := full_turn (n := n) (by omega)
  have hneg : sin (2*((e-a).val:ℝ)*theta n) < 0 := by
    rw [← neg_neg (sin (2*((e-a).val:ℝ)*theta n)),← sin_two_pi_sub,neg_lt_zero]
    exact sin_pos_of_pos_of_lt_pi
      (by nlinarith [mul_lt_mul_of_pos_right h2 ht])
      (by nlinarith [mul_lt_mul_of_pos_right h1 ht])
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hneg) (Gon.sin_pos hn)).not_ge h

theorem last_half (hn : 3 ≤ n) (h : slack n e b ≤ slack n e (b+1)) :
    2*(b-e).val ≤ n := by
  rw [slack_swap e b,← slack_swap b e] at h
  exact first_half hn h

theorem interval_rows (hn : 3 ≤ n) (hs : 0 < (b-a).val)
    (h1 : slack n e (a+1) ≤ slack n e a) (h2 : slack n e b ≤ slack n e (b+1)) :
    (e-a).val ≤ (b-a).val := by
  have h := first_half hn h1
  have h' := last_half hn h2
  have hx : b-e = b-a - (e-a) := by abel
  rw [hx,Fin.val_sub] at h'
  by_contra! he
  rw [Nat.mod_eq_of_lt (by omega)] at h'
  omega

end RankCompetition.NR01.Odd.Cubic
