import SixPhysicalScale
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def sixSourceEven (u:ℕ→ℝ):P:=∑ m∈Finset.range 17,C (u (2*m))*X^m
def sixSourceOdd (u:ℕ→ℝ) (γ:ℝ):P:=∑ m∈Finset.range 16,C (u (2*m+1)/γ)*X^m
def sixSourceShiftEven (u:ℕ→ℝ) (c:ℝ):P:=(sixSourceEven u).comp (X-C c)
def sixSourceShiftOdd (u:ℕ→ℝ) (c γ:ℝ):P:=(sixSourceOdd u γ).comp (X-C c)
def sixSourceShiftSlots (u:ℕ→ℝ) (c γ:ℝ) (k:Fin 33):ℝ:=
  if k.val%2=0 then (sixSourceShiftEven u c).coeff (k.val/2) else
    (sixSourceShiftOdd u c γ).coeff (k.val/2)

theorem sixSourceEven_degree (u:ℕ→ℝ): (sixSourceEven u).natDegree≤16:=by
  unfold sixSourceEven
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_X_pow_le _ _).trans
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem sixSourceOdd_degree (u:ℕ→ℝ) (γ:ℝ): (sixSourceOdd u γ).natDegree≤15:=by
  unfold sixSourceOdd
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_X_pow_le _ _).trans
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem sixSourceShiftEven_degree (u:ℕ→ℝ) (c:ℝ): (sixSourceShiftEven u c).natDegree<17:=by
  unfold sixSourceShiftEven
  have h:=Polynomial.natDegree_comp_le (p:=sixSourceEven u) (q:=(X:P)-C c)
  rw [natDegree_X_sub_C,mul_one] at h
  exact lt_of_le_of_lt (h.trans (sixSourceEven_degree u)) (by decide)

theorem sixSourceShiftOdd_degree (u:ℕ→ℝ) (c γ:ℝ): (sixSourceShiftOdd u c γ).natDegree<16:=by
  unfold sixSourceShiftOdd
  have h:=Polynomial.natDegree_comp_le (p:=sixSourceOdd u γ) (q:=(X:P)-C c)
  rw [natDegree_X_sub_C,mul_one] at h
  exact lt_of_le_of_lt (h.trans (sixSourceOdd_degree u γ)) (by decide)

/-- The finite 33-coordinate slot decode is exactly the even and odd
disjoint sums, with no expansion of the substituted polynomials. -/
theorem six_decode_split (Z U p q:P):
    decodeSlots Z U (fun k:Fin 33=>if k.val%2=0 then p.coeff (k.val/2)
      else q.coeff (k.val/2)) =
    (∑ i∈Finset.range 17,C (p.coeff i)*Z^i)+
      U*(∑ i∈Finset.range 16,C (q.coeff i)*Z^i):=by
  norm_num [decodeSlots,slotBasis,smul_eq_C_mul,Fin.sum_univ_succ,Finset.sum_range_succ]
  ring

theorem six_poly_comp_sum (p Z:P) {n:ℕ} (hp:p.natDegree<n):
    (∑ i∈Finset.range n,C (p.coeff i)*Z^i)=p.comp Z:=by
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp]

theorem six_source_even_eval (u:ℕ→ℝ):
    (sixSourceEven u).comp ((X:P)^2)=∑ m∈Finset.range 17,C (u (2*m))*X^(2*m):=by
  unfold sixSourceEven
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,pow_mul]

theorem six_source_odd_eval (u:ℕ→ℝ) (γ:ℝ) (hg:γ≠0):
    (C γ*X)*(sixSourceOdd u γ).comp ((X:P)^2)=
      ∑ m∈Finset.range 16,C (u (2*m+1))*X^(2*m+1):=by
  unfold sixSourceOdd
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hh:γ*(u (2*m+1)/γ)=u (2*m+1):=by field_simp
  have he:(C γ*X)*(C (u (2*m+1)/γ)*(X^2)^m)=
      C (γ*(u (2*m+1)/γ))*((X:P)^(2*m)*X):=by
    simp only [map_mul,pow_mul]
    ring
  rw [he,hh,pow_succ]

/-- Exact original source coefficient reconstruction in the X coordinate. -/
theorem six_source_shift_reconstruct (u:ℕ→ℝ) (c γ:ℝ) (hg:γ≠0):
    decodeSlots ((X:P)^2+C c) (C γ*X) (sixSourceShiftSlots u c γ)=
      ∑ m∈Finset.range 33,C (u m)*X^m:=by
  unfold sixSourceShiftSlots
  rw [six_decode_split,six_poly_comp_sum _ _ (sixSourceShiftEven_degree u c),
    six_poly_comp_sum _ _ (sixSourceShiftOdd_degree u c γ)]
  unfold sixSourceShiftEven sixSourceShiftOdd
  rw [comp_assoc,comp_assoc]
  have he:((X:P)-C c).comp (X^2+C c)=X^2:=by simp [sub_comp]
  rw [he,six_source_even_eval,six_source_odd_eval u γ hg]
  norm_num [Finset.sum_range_succ]
  ring

/-- Actual unshifted-to-shifted binomial coefficient expansion, including
all source rows. The algebraic top-row eliminations can be performed on
this identity before taking absolute bounds. -/
theorem six_source_even_coeff (u:ℕ→ℝ) (c:ℝ) (i:ℕ):
    (sixSourceShiftEven u c).coeff i=
      ∑ m∈Finset.range 17,u (2*m)*(m.choose i:ℝ)*(-c)^(m-i):=by
  unfold sixSourceShiftEven sixSourceEven
  rw [show (X:P)-C c=X+C (-c) by simp [sub_eq_add_neg]]
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem six_source_odd_coeff (u:ℕ→ℝ) (c γ:ℝ) (i:ℕ):
    (sixSourceShiftOdd u c γ).coeff i=
      ∑ m∈Finset.range 16,(u (2*m+1)/γ)*(m.choose i:ℝ)*(-c)^(m-i):=by
  unfold sixSourceShiftOdd sixSourceOdd
  rw [show (X:P)-C c=X+C (-c) by simp [sub_eq_add_neg]]
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  apply Finset.sum_congr rfl
  intro m _
  ring

#print axioms six_source_shift_reconstruct
#print axioms six_source_even_coeff
#print axioms six_source_odd_coeff
end
end ChapterSixVolume
