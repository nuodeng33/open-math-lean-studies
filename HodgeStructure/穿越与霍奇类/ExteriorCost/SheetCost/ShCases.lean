import ShGram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Finset Classical
namespace Sheet

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V] (s : Family I V)

def atRow (i l : I) : ℚ := if l=i then 1 else 0

theorem row_form (i : I) : roots s (atRow i) = s.root i := by
  simp [roots,atRow,ite_smul]

theorem row_loss (i : I) : price s (atRow i) =
    2*s.d*s.e - 2*s.e - s.d*gram s i i := by
  simp [price,atRow,ite_pow,ite_mul,mul_ite]

theorem single (i : I) (hi : s.root i ∈ s.hod)
    {m a : ℚ} (g : gram s i i = a*m^2) :
    s.d*a*m^2 ≤ 2*s.e*(s.d-1) := by
  rw [← row_form] at hi
  have pos := (sharp_matrix s (atRow i) hi).1
  rw [row_loss,g] at pos
  linarith

theorem threshold (i : I) {m a C : ℚ} (hm : 0 < m)
    (large : 2*C < a*m) (size : s.e ≤ C*m) (g : gram s i i = a*m^2) :
    s.root i ∉ s.hod := by
  intro h
  have d : 0 < s.d := lt_trans zero_lt_one s.dpos
  have small : 2*s.e < a*m^2 := by linarith [mul_lt_mul_of_pos_right large hm]
  linarith [single s i h g,mul_lt_mul_of_pos_left small d,s.epos]

theorem cannot_pay (c : I → ℚ) (g :
    2*s.e*(∑ i, c i ^ 2) < ∑ i, ∑ l, c i * c l * gram s i l) :
    roots s c ∉ s.hod := by
  intro h
  have d : 0 < s.d := lt_trans zero_lt_one s.dpos
  have z := (sharp_matrix s c h).1
  unfold price at z
  linarith [mul_lt_mul_of_pos_left g d, mul_nonneg s.epos.le (sq_nonneg (∑ i, c i))]

theorem independent (h : ∀ i j, i ≠ j → gram s i j = 0)
    (hbig : ∀ i, 2*s.e < gram s i i) (c : I → ℚ) (hc : roots s c ∈ s.hod) :
    c = 0 := by
  by_contra bad
  have nz : ∃ i, c i ≠ 0 := by
    by_contra! hn
    exact bad (funext hn)
  apply cannot_pay s c _ hc
  have eq (i : I) : (∑ l, c i * c l * gram s i l) = c i^2 * gram s i i := by
    rw [sum_eq_single i]
    · rw [pow_two]
    · intro b _ hne; rw [h i b (Ne.symm hne),mul_zero]
    · simp
  simp only [eq,mul_sum]
  apply sum_lt_sum
  · intro i _
    rw [mul_comm (2*s.e)]
    exact mul_le_mul_of_nonneg_left (hbig i).le (sq_nonneg _)
  · obtain ⟨i,hi⟩ := nz
    refine ⟨i,mem_univ i,?_⟩
    rw [mul_comm (2*s.e)]
    exact mul_lt_mul_of_pos_left (hbig i) (sq_pos_of_ne_zero hi)

end Sheet
