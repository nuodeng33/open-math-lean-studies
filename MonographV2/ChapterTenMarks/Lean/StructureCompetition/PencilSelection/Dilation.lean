module

public import StructureCompetition.PencilSelection.MonomialSolution

/-!
# Assigned-degree dilations in the real polynomial ring

ONE-DIRECTION.md §1. An old readout is scaled with its assigned
weight, even when its actual degree is smaller. At full weight
this agrees with the ordinary scaleRoots operation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def dilate (r : ℝ) (n : ℕ) (f : ℝ[X]) := C (r^n)*f.comp (C r⁻¹*X)

variable {r a : ℝ} {i j m n : ℕ} {p q : ℝ[X]}

theorem dilate_add (r : ℝ) (n : ℕ) (p q : ℝ[X]) :
    dilate r n (p+q) = dilate r n p+dilate r n q := by
  rw [dilate,dilate,dilate,add_comp,mul_add]

theorem dilate_mul (r : ℝ) (m n : ℕ) (p q : ℝ[X]) :
    dilate r (m+n) (p*q) = dilate r m p*dilate r n q := by
  rw [dilate,dilate,dilate,mul_comp,pow_add,map_mul]
  ring

theorem dilate_coeff_raw (r : ℝ) (n : ℕ) (p : ℝ[X]) (i : ℕ) :
    (dilate r n p).coeff i = r^n*(p.coeff i*(r⁻¹)^i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [dilate_add,coeff_add,hp,hq,coeff_add];ring
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial,dilate,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,
      coeff_C_mul,coeff_C_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst j;ring
    ring

theorem dilate_coeff (hr : r ≠ 0) (hi : i ≤ n) (p : ℝ[X]) :
    (dilate r n p).coeff i = r^(n-i)*p.coeff i := by
  rw [dilate_coeff_raw,inv_pow,show r^n = r^(n-i)*r^i by
    rw [← pow_add,Nat.sub_add_cancel hi]]
  field_simp

theorem dilate_degree (hr : r ≠ 0) (n : ℕ) (p : ℝ[X]) :
    (dilate r n p).natDegree = p.natDegree := by
  rw [dilate,natDegree_C_mul (pow_ne_zero _ hr),natDegree_comp,
    natDegree_C_mul_X _ (inv_ne_zero hr),mul_one]

theorem dilate_roots (hr : r ≠ 0) (hp : p.natDegree = n) :
    dilate r n p = p.scaleRoots r := by
  ext i
  rw [coeff_scaleRoots,hp]
  rcases le_or_gt i n with hi|hi
  · rw [dilate_coeff hr hi,mul_comm]
  rw [dilate_coeff_raw,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),zero_mul,mul_zero,zero_mul]

theorem dilate_offset (h : m ≤ n) (a : ℝ) (p : ℝ[X]) :
    dilate r n (C a*p) = C (r^(n-m)*a)*dilate r m p := by
  rw [dilate,dilate,mul_comp,C_comp,show r^n=r^(n-m)*r^m by
    rw [← pow_add,Nat.sub_add_cancel h],map_mul,map_mul]
  ring

theorem dilate_monomial (hr : r ≠ 0) (hi : i ≤ n) (a : ℝ) :
    dilate r n (C a*X^i) = C (r^(n-i)*a)*X^i := by
  rw [dilate_offset hi]
  congr 1
  ext j
  by_cases hh : j=i
  · subst j;rw [dilate_coeff hr le_rfl,Nat.sub_self,pow_zero,one_mul]
  rw [dilate_coeff_raw,coeff_X_pow,ite_eq_right hh,zero_mul,mul_zero]

theorem dilate_pow (hr : r ≠ 0) (i : ℕ) : dilate r i (X^i) = X^i := by
  simpa using dilate_monomial hr (le_refl i) 1

end
end StructureCompetition.PencilSelection
