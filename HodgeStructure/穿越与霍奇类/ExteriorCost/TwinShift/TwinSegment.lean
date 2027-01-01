import TwinPackage
import Mathlib.Algebra.Polynomial.Eval.Degree

open Polynomial
namespace TwinShift
variable {R : Type*} [CommRing R] {z : R}

noncomputable def edge (z : R) (i : ℕ) : R[X] := 1-C (z^i)*X
noncomputable def segment (z : R) (i : ℕ) (s : ℕ) : R[X] :=
  ∏ j ∈ Finset.range s, edge z (i+j)

theorem edge_zero (z : R) (i : ℕ) : (edge z i).coeff 0=1 := by
  simp [edge]

theorem edge_first (z : R) (i : ℕ) : (edge z i).coeff 1= -(z^i) := by
  rw [edge,coeff_sub,coeff_one,coeff_C_mul_X]
  simp

theorem edge_deg [Nontrivial R] (z : R) (i : ℕ) : (edge z i).natDegree ≤ 1 := by
  unfold edge
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simp
  · apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X, zero_add]

theorem seg_succ (z : R) (i s : ℕ) :
    segment z i (s+1) = segment z i s * edge z (i+s) := by
  unfold segment
  rw [Finset.prod_range_succ]

theorem seg_zero (z : R) (i s : ℕ) : (segment z i s).coeff 0=1 := by
  induction s with
  | zero => simp [segment]
  | succ s ih => rw [seg_succ, coeff₀, edge_zero, ih, one_mul]

theorem seg_deg [Nontrivial R] (z : R) (i s : ℕ) : (segment z i s).natDegree ≤ s := by
  induction s with
  | zero => simp [segment]
  | succ s ih =>
    rw [seg_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih (edge_deg z _))

theorem seg_first (z : R) (s : ℕ) :
    (segment z 0 s).coeff 1 = -(∑ i ∈ Finset.range s, z^i) := by
  induction s with
  | zero => simp [segment,coeff_one]
  | succ s ih =>
    rw [seg_succ,coeff₁,edge_first,edge_zero,seg_zero,ih,Finset.sum_range_succ,Nat.zero_add]
    ring

theorem seg_nonzero {s : ℕ} (h : z^s≠1) : (segment z 0 s).coeff 1 ≠ 0 := by
  rw [seg_first,neg_ne_zero]
  intro hs
  have e := geom_sum_mul z s
  rw [hs,zero_mul] at e
  exact h (sub_eq_zero.mp e.symm)

theorem seg_cat (z : R) (i s r : ℕ) :
    segment z i s * segment z (i+s) r = segment z i (s+r) := by
  induction r with
  | zero => simp [segment]
  | succ r ih =>
    rw [seg_succ,←mul_assoc,ih, Nat.add_succ, seg_succ z i (s+r),Nat.add_assoc i s r]

theorem seg_move (z : R) (i s : ℕ) :
    (segment z i s).comp (C z*X) = segment z (i+1) s := by
  induction s with
  | zero => simp [segment]
  | succ s ih =>
    rw [seg_succ,mul_comp,ih,seg_succ, show i+1+s=i+s+1 by omega]
    congr 1
    simp only [edge,sub_comp,one_comp,mul_comp,C_comp,X_comp,pow_succ,map_mul]
    ring

end TwinShift
