module

public import RankCompetition.NR01.ShadowComplementary

/-!
# Ordering side slacks on the circular grid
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

variable [NeZero n] {a b i j : Fin n}

theorem slack_swap (i j : Fin n) : slack n i (j+1) = slack n j i := by
  rw [(step_slack _ _).1,angle_slack,← cos_neg (ray i - _)]
  congr 2
  ring

omit [NeZero n] in
theorem shifted_slack (a i : Fin n) :
    slack n a i = cos (theta n) - cos ((2*((i-a).val : ℝ)-1)*theta n) := by
  have hle : ∀ x y : Fin n, y.val ≤ x.val → (x-y).val = x.val-y.val := by
    intro x y h
    rw [Fin.val_sub,show n-y.val+x.val = n+(x.val-y.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hlt : ∀ x y : Fin n, x.val < y.val → (x-y).val = n-y.val+x.val := by
    intro x y h
    rw [Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
  rw [angle_slack]
  unfold ray
  rcases le_or_gt a.val i.val with h|h
  · rw [hle _ _ h,Nat.cast_sub h]
    congr 2
    ring
  rw [hlt _ _ h,Nat.cast_add,Nat.cast_sub a.isLt.le]
  have ht := full_turn (by omega : 0 < n)
  rw [show (2*((n:ℝ)-a.val+i.val)-1)*theta n =
    2*(i.val:ℝ)*theta n-(2*(a.val:ℝ)*theta n + theta n)+2*π by linear_combination 2*ht,
    cos_add_two_pi]

theorem minimum_slack (hn : 3 ≤ n) {i x : Fin n} (h : 0 < slack n i x) :
    cos (theta n) - cos (3*theta n) ≤ slack n i x := by
  have hh : 2 ≤ (x-i).val := by
    by_contra! h'
    have e : x-i = 0 ∨ x-i = 1 := by
      rw [Fin.ext_iff,Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt (by omega)]
      simp only [Fin.val_zero]
      omega
    apply h.ne'
    apply (zero_at hn).mpr
    rcases e with e|e
    · exact Or.inl (sub_eq_zero.mp e)
    exact Or.inr (by rw [sub_eq_iff_eq_add] at e; rw [e,add_comm])
  have h1 : (2:ℝ) ≤ (x-i).val := by exact_mod_cast hh
  have h2 : ((x-i).val:ℝ)+1 ≤ n := by exact_mod_cast (x-i).isLt
  rw [shifted_slack]
  apply sub_le_sub_left
  have ht := positive_step (n := n) (by omega)
  have hlow : 3*theta n ≤ (2*((x-i).val : ℝ)-1)*theta n := by
    nlinarith [mul_le_mul_of_nonneg_right h1 ht.le]
  have hhigh : (2*((x-i).val : ℝ)-1)*theta n ≤ 2*π-3*theta n := by
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le,full_turn (n := n) (by omega)]
  by_cases hm : (2*((x-i).val : ℝ)-1)*theta n ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) hm hlow
  rw [← cos_two_pi_sub ((2*((x-i).val : ℝ)-1)*theta n)]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

theorem next_slack (a : Fin n) :
    slack n a (a+1+1) = cos (theta n) - cos (3*theta n) := by
  rw [slack_swap a (a+1),(step_slack a a).2.1,
    show ray a - (ray a + theta n) - 2*theta n = -(3*theta n) by ring,cos_neg]

theorem side_diff (a e : Fin n) :
    slack n e a - slack n e (a+1) =
      2 * sin (2*((e-a).val:ℝ)*theta n) * sin (theta n) := by
  rw [slack_swap e a,← slack_swap a e,(step_slack a e).1,angle_slack a e]
  have he : 2*((e-a).val:ℝ)*theta n =
      ray e - ray a ∨ 2*((e-a).val:ℝ)*theta n = ray e - ray a + 2*π := by
    unfold ray
    rw [Fin.val_sub]
    by_cases h : a.val ≤ e.val
    · left
      rw [show n-a.val+e.val = n+(e.val-a.val) by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega),Nat.cast_sub h]
      ring
    right
    rw [Nat.mod_eq_of_lt (by omega),Nat.cast_add,Nat.cast_sub a.isLt.le]
    linear_combination 2*full_turn (n := n) (by omega)
  have h' : sin (2*((e-a).val:ℝ)*theta n) = sin (ray e - ray a) := by
    rcases he with he|he
    · rw [he]
    rw [he,sin_add_two_pi]
  rw [h',show ray e - (ray a+theta n) = ray e - ray a - theta n by ring,
    show ray e - ray a - theta n + 2*theta n = ray e - ray a + theta n by ring,
    cos_add,cos_sub (ray e-ray a) (theta n)]
  ring

end RankCompetition.NR01.Odd.Cubic
