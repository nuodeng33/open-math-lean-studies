module

public import StructureCompetition.CubicArithmetic.Clear

/-! The floor and ceiling used by the integer dyadic sign test, including exact squares and signed coefficients. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology

namespace DyadicTest

def numer (d r : ℕ) := d*d*r
def extra (n : ℕ) : ℤ := if n.sqrt*n.sqrt = n then 0 else 1

def low (d : ℕ) (a : IntegralTerm) : ℤ :=
  a.1 * (numer d a.2).sqrt + min a.1 0 * extra (numer d a.2)

def high (d : ℕ) (a : IntegralTerm) : ℤ :=
  a.1 * (numer d a.2).sqrt + max a.1 0 * extra (numer d a.2)

def lo (d : ℕ) (l : List IntegralTerm) := (l.map (low d)).sum
def hi (d : ℕ) (l : List IntegralTerm) := (l.map (high d)).sum
def weight (l : List IntegralTerm) := (l.map fun a => |a.1|).sum

lemma grid_cell (d r : ℕ) :
    ((numer d r).sqrt:ℝ) ≤ d * Real.sqrt r ∧
    (d:ℝ) * Real.sqrt r ≤ (numer d r).sqrt + (extra (numer d r):ℝ) := by
  let a := numer d r
  have he : ((d:ℝ) * Real.sqrt r)^2 = a := by
    rw [mul_pow,Real.sq_sqrt (by positivity),pow_two]
    simp [a,numer]
  have hn : 0 ≤ (d:ℝ) * Real.sqrt r := by positivity
  have hl : (a.sqrt:ℝ)^2 ≤ a := by rw [pow_two]; exact_mod_cast Nat.sqrt_le a
  constructor
  · exact le_of_sq_le_sq (hl.trans_eq he.symm) hn
  · change _ ≤ (a.sqrt:ℝ) + (extra a:ℝ)
    apply le_of_sq_le_sq
    · rw [he]
      by_cases h : a.sqrt * a.sqrt = a
      · rw [extra,ite_eq_left h,Int.cast_zero,add_zero,pow_two]
        exact_mod_cast h.symm.le
      · rw [extra,ite_eq_right h,Int.cast_one,pow_two]
        exact_mod_cast (Nat.lt_succ_sqrt a).le
    · unfold extra
      split <;> positivity

lemma signed_cell (d : ℕ) (a : IntegralTerm) :
    (low d a:ℝ) ≤ d * ((a.1:ℝ) * Real.sqrt a.2) ∧
    (d:ℝ) * ((a.1:ℝ) * Real.sqrt a.2) ≤ (high d a:ℝ) := by
  obtain ⟨hl,hh⟩ := grid_cell d a.2
  unfold low high
  rw [mul_left_comm]
  by_cases h : 0 ≤ a.1
  · rw [min_eq_right h,max_eq_left h,zero_mul,add_zero]
    push_cast
    rw [← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left hl (by exact_mod_cast h),
      mul_le_mul_of_nonneg_left hh (by exact_mod_cast h)⟩
  · have hn := (not_le.mp h).le
    rw [min_eq_left hn,max_eq_right hn,zero_mul,add_zero]
    push_cast
    rw [← mul_add]
    exact ⟨mul_le_mul_of_nonpos_left hh (by exact_mod_cast hn),
      mul_le_mul_of_nonpos_left hl (by exact_mod_cast hn)⟩

lemma signed_width (d : ℕ) (a : IntegralTerm) : high d a - low d a ≤ |a.1| := by
  simp only [high,low,add_sub_add_left_eq_sub,extra]
  split
  · simpa only [mul_zero,sub_zero] using abs_nonneg a.1
  · rw [mul_one,mul_one]
    by_cases h : 0 ≤ a.1
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg h, sub_zero]
    · have hn := (not_le.mp h).le
      rw [min_eq_left hn,max_eq_right hn,abs_of_nonpos hn,zero_sub]

theorem grid_bounds (d : ℕ) (l : List IntegralTerm) :
    (lo d l:ℝ) ≤ d * readZ l ∧ (d:ℝ) * readZ l ≤ (hi d l:ℝ) ∧
      hi d l - lo d l ≤ weight l := by
  induction l with
  | nil => simp [lo,hi,readZ,weight]
  | cons a l ih =>
    simp only [lo,hi,readZ,weight,List.map_cons,List.sum_cons,Int.cast_add,mul_add] at ih ⊢
    refine ⟨add_le_add (signed_cell d a).1 ih.1,add_le_add (signed_cell d a).2 ih.2.1,?_⟩
    rw [add_sub_add_comm]
    exact add_le_add (signed_width d a) ih.2.2

end DyadicTest

end StructureCompetition.CubicArithmetic
