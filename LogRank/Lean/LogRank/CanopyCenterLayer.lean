module

public import LogRank.CanopyBase

/-! A finite layer sum converts two directional tails to a second moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real Matrix Moment
open scoped Classical
variable {X H J : Type} [Fintype H] [Fintype J] {U V T : Finset X}
    {K : ℕ} {a b s R E : ℝ} {x : X → H → ℝ} {o : H → ℝ}


namespace Center

theorem layer_scalar (g : ℝ) (n : ℕ) (h : g ≤ (n:ℝ)+2) :
    g ≤ 2 + ∑ j ∈ range n, if (j:ℝ)+2 ≤ g then (1:ℝ) else 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_total ((n:ℝ)+2) g with hn|hn
    · have he : ∑ j ∈ range n, (if (j:ℝ)+2 ≤ g then (1:ℝ) else 0) = n := by
        have h₁ (j : ℕ) (hj : j ∈ range n) : (j:ℝ)+2 ≤ g :=
          (add_le_add_left (Nat.cast_le.mpr (mem_range.mp hj).le) 2).trans hn
        rw [sum_congr rfl (fun j hj => ite_eq_left (h₁ j hj)),sum_const,card_range,
          nsmul_eq_mul,mul_one]
      rw [he,ite_eq_left hn]
      rw [Nat.cast_succ] at h
      linarith only [h]
    exact (ih hn).trans (add_le_add le_rfl (le_add_of_nonneg_right (by split <;> norm_num)))

theorem layer_exp (n : ℕ) :
    ∑ j ∈ range n, exp (-((j:ℝ)+1)) ≤ 1 := by
  have h (j : ℕ) : exp (-((j:ℝ)+1)) ≤ exp (-(j:ℝ)) - exp (-((↑(j+1)):ℝ)) := by
    have he : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
    have hg := mul_le_mul_of_nonneg_right he (exp_pos (-((j:ℝ)+1))).le
    rw [← Real.exp_add,show 1 + -((j:ℝ)+1) = -(j:ℝ) by ring] at hg
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hg]
  apply (sum_le_sum (s := range n) fun i _ => h i).trans
  rw [sum_range_sub' (fun j => exp (-(j:ℝ))),Nat.cast_zero,neg_zero,Real.exp_zero]
  exact sub_le_self _ (exp_pos _).le

theorem layer_sum (g : X → ℝ) (hb : ∀ i ∈ U, g i ≤ b)
    (h : ∀ j : ℕ, (∑ i ∈ U, if (j:ℝ)+2 ≤ g i then (1:ℝ) else 0) ≤
      2 * (U.card:ℝ) * exp (-((j:ℝ)+1))) :
    ∑ i ∈ U, g i ≤ 4 * (U.card:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have hh (i : X) (hi : i ∈ U) := layer_scalar (g i) n
    (by linarith only [hb i hi,hn])
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  have he := sum_le_sum (s := range n) (fun j _ => h j)
  rw [← Finset.mul_sum] at he
  have hr := he.trans (mul_le_of_le_one_right (by positivity) (layer_exp n))
  linarith only [hr]

end Center

end LogRank.Canopy
