module

public import StructureCompetition.PencilSelection.SeedChart

/-!
# Error bounds for signed integer division

PENCIL-SELECTION.md §1. All interval operations work at one fixed
precision. The Euclidean quotient differs from the real ratio by
at most one, even when the divisor is negative.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem rounded_integer (a b : ℤ) (hb : b ≠ 0) :
    |(a:ℝ)/b - ((a/b:ℤ):ℝ)| ≤ 1 := by
  have hv : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have h : ((a%b:ℤ):ℝ) + b*((a/b:ℤ):ℝ) = a := by exact_mod_cast Int.emod_add_mul_ediv a b
  have ht : ((a%b:ℤ):ℝ) ≤ |(b:ℝ)| := by exact_mod_cast (Int.emod_lt a hb).le
  have hz : 0 ≤ ((a%b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hb
  rw [show (a:ℝ)/b - ((a/b:ℤ):ℝ) = ((a%b:ℤ):ℝ)/b by
    field_simp;linarith only [h],abs_div,abs_of_nonneg hz]
  exact (div_le_one (abs_pos.mpr hv)).mpr ht

theorem rounded_radius {u : ℝ} {m n : ℕ} (hn : 0 < n) (h : |u| *n ≤ m) :
    |u| ≤ ((m/n+1:ℕ):ℝ) := by
  have hh : (m:ℝ) < (n:ℝ)*((m/n+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_mul_div_succ m hn
  exact le_of_mul_le_mul_right ((h.trans hh.le).trans_eq (mul_comm ..)) (by positivity)

theorem rounded_ball {x : ℝ} {a b : ℤ} {m n : ℕ} (hb : b ≠ 0) (hn : 0 < n)
    (h : |x-(a:ℝ)/b| *n ≤ m) : |x-((a/b:ℤ):ℝ)| ≤ ((m/n+2:ℕ):ℝ) := by
  have he := (abs_add_le ..).trans (add_le_add (rounded_radius hn h) (rounded_integer a b hb))
  rw [sub_add_sub_cancel] at he
  exact he.trans_eq (by push_cast;ring)

theorem midpoint_mul {a b x y r s : ℝ} (hx : |x-a| ≤ r) (hy : |y-b| ≤ s) :
    |x*y-a*b| ≤ |a| *s+r*|b|+r*s := by
  rw [show x*y-a*b = (a*(y-b)+(x-a)*b)+(x-a)*(y-b) by ring]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (abs_product_bound le_rfl hy)
      (abs_product_bound hx le_rfl))) (abs_product_bound hx hy))

theorem midpoint_inverse {a x r u : ℝ} (hx : |x*u-a| ≤ r) (ha : r < |a|) :
    |x⁻¹*u-u^2/a| *(|a| *(|a|-r)) ≤ u^2*r := by
  have ht : 0 < |a|-r := sub_pos.mpr ha
  have he : |a|-r ≤ |x*u| := by
    have h := abs_sub_abs_le_abs_sub a (x*u)
    rw [abs_sub_comm] at h
    linarith only [h,hx]
  have hh := (abs_pos.mp (ht.trans_le he))
  have hn := abs_pos.mp ((abs_nonneg _).trans_lt (hx.trans_lt ha))
  have hg : x ≠ 0 := left_ne_zero_of_mul hh
  calc
    _ ≤ |x⁻¹*u-u^2/a| *(|a| *|x*u|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (abs_nonneg _)
    _ = u^2*|x*u-a| := by
      rw [← abs_mul,← abs_mul,show (x⁻¹*u-u^2/a)*(a*(x*u))=u^2*(a-x*u) by
        field_simp,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (sq_nonneg _)

end
end StructureCompetition.PencilSelection
