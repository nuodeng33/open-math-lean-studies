module

public import StructureCompetition.SevenMarks.Thin
public import StructureCompetition.SevenMarks.PolynomialCount

/-!
# Four positions at most when all marking tests vanish identically

SEVEN-MARK-BOUND-CHECK.md §2. A nonzero quadratic coefficient
in the last row would make the second square positive near infinity.
Thus only a single affine zero of this row is available.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {y : Curve}

theorem Curve.axial_lead (h : y.valid) (hi : y.identical) (hf : y.positions.Finite) :
    (-y.axes.2.2)⁻¹ * (y.row 5).coeff 2 = y.W.b^2 := by
  obtain ⟨h₁,h₂⟩ := Curve.only_zeros h hi hf
  have hx := (y.leading 1).head.symm
  have hy := (y.leading 2).head.symm
  rw [h₁,coeff_zero,six_Q] at hx
  rw [h₂,coeff_zero,six_Q] at hy
  simp [h.2] at hx hy
  rw [(y.leading 5).head,six_Q]
  simp [hx,hy,h.1]

theorem Curve.axial_degree (h : y.valid) (hi : y.identical) (hf : y.positions.Finite) :
    (y.row 5).natDegree ≤ 1 := by
  have hl := Curve.axial_lead h hi hf
  by_contra! hm
  let f := C (-y.axes.2.2)⁻¹*y.row 5
  have hp : (y.row 5).natDegree = 2 := le_antisymm (y.leading 5).bound hm
  have hq : f.natDegree = 2 := by
    unfold f
    rw [natDegree_C_mul_of_isUnit
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (neg_ne_zero.mpr h.1))),hp]
  have hn : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hc : 0 ≤ f.leadingCoeff := by
    rw [← coeff_natDegree,hq]
    change 0 ≤ (C _*y.row 5).coeff 2
    rw [coeff_C_mul,hl]
    exact sq_nonneg _
  have he := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hn hc).eventually_gt_atTop 0
  obtain ⟨t,ht,hu,hv⟩ := ((Curve.positive_tail h).and
    (he.and (bounded_away (Curve.missing hf)))).exists
  apply hv
  apply Curve.axial_marked h hi (Curve.only_zeros h hi hf) ht
  rw [axial,← y.evaluate,div_eq_mul_inv,neg_mul,← mul_neg,← inv_neg,mul_comm]
  simpa only [f,eval_mul,eval_C] using hu.le

theorem Curve.axial_bound (h : y.valid) (hi : y.identical) (hf : y.positions.Finite) :
    y.positions.ncard ≤ 4 := by
  have h₀ := (Curve.monic h).1.ne_zero
  have h₅ := Curve.last_nonzero h hi hf
  have he (t : ℝ) (ht : y.marked t) : (y.row 0*y.row 5).IsRoot t := by
    rw [IsRoot,eval_mul,mul_eq_zero]
    exact Curve.axial_root h hi hf ht
  have hd := natDegree_mul_le (p:=y.row 0) (q:=y.row 5) |>.trans
    (Nat.add_le_add (y.leading 0).bound (Curve.axial_degree h hi hf))
  exact (Curve.count_test (n:=3) (mul_ne_zero h₀ h₅) he (hd.trans (by decide))
    (fun _ => hd)).2

end
end StructureCompetition.SevenMarks
