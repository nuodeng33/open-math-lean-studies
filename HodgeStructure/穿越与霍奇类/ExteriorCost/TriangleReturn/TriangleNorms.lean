import TriangleTerms

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I]

theorem v_nn (u : I → ℝ) : 0 ≤ vMass u := sum_nonneg (fun _ _ => sq_nonneg _)

theorem e_nn (E : Cube I) : 0 ≤ energy E := sum_nonneg (fun _ _ => mass_nn _)

structure Names (c u : I → ℝ) (d : I → I → ℝ) (E : Cube I)
    (b U D W : ℝ) : Prop where
  hb : 0 ≤ b
  hu : 0 ≤ U
  hd : 0 ≤ D
  hw : 0 ≤ W
  cb : vMass c = b^2
  vu : vMass u = U^2
  md : mass d = D^2
  ew : energy E = W^2

theorem named (c u : I → ℝ) (d : I → I → ℝ) (E : Cube I) :
    ∃ b U D W, Names c u d E b U D W :=
  ⟨Real.sqrt (vMass c),Real.sqrt (vMass u),Real.sqrt (mass d),Real.sqrt (energy E),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    (Real.sq_sqrt (v_nn _)).symm,(Real.sq_sqrt (v_nn _)).symm,
    (Real.sq_sqrt (mass_nn _)).symm,(Real.sq_sqrt (e_nn _)).symm⟩

variable {c u : I → ℝ} {d : I → I → ℝ} {E : Cube I} {b U D W : ℝ}

theorem Names.bound (h : Names c u d E b U D W) (i : I) : |c i| ≤ b := by
  have ht := single_le_sum (s:=univ) (f:=fun j => c j^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  have he := sq_le_sq.mp (ht.trans_eq h.cb)
  exact he.trans_eq (abs_of_nonneg h.hb)

theorem dBound (d : I → I → ℝ) : (∑ i, d i i^2) ≤ mass d :=
  sum_le_sum fun i _ => single_le_sum (s:=univ) (f:=fun j => d i j^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem Names.diag (h : Names c u d E b U D W) : |innerDiag c d| ≤ b*D := by
  have h0 := (dBound d).trans_eq h.md
  have hh := sum_mul_sq_le_sq_mul_sq univ c (fun i => d i i)
  have hcb : (∑ i, c i^2) = b^2 := h.cb
  rw [hcb] at hh
  have hv := mul_le_mul_of_nonneg_left h0 (v_nn c)
  rw [h.cb,←mul_pow] at hv
  exact (sq_le_sq.mp (hh.trans hv)).trans_eq (abs_of_nonneg (mul_nonneg h.hb h.hd))

theorem Names.quad (h : Names c u d E b U D W) : |quadDiag c d| ≤ D*b^2 := by
  have h0 := (dBound d).trans_eq h.md
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => d i i) (fun i => c i^2)
  have hv : ∑ i, (c i^2)^2 ≤ (b^2)^2 := by
    have he : (∑ i, c i^2 * c i^2) ≤ ∑ i, c i^2 * b^2 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sq_le_sq.mpr ((h.bound i).trans_eq (abs_of_nonneg h.hb).symm)
    rw [← sum_mul,show (∑ i, c i^2)=b^2 from h.cb] at he
    simpa only [pow_two] using he
  have he := hh.trans (mul_le_mul h0 hv (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  rw [←mul_pow] at he
  exact (sq_le_sq.mp he).trans_eq (abs_of_nonneg (mul_nonneg h.hd (sq_nonneg _)))

end TriangleReturn
