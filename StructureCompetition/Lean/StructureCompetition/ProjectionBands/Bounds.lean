module

public import StructureCompetition.ProjectionBands.Slice
public import StructureCompetition.RealProjection.RootBounds

/-! An enclosing interval with polynomial endpoints for constant leading data. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open scoped NNReal

def Fixed (p : Param E) (n : ℕ) (c : ℝ) :=
  ∀ x, (p.map (point x)).natDegree = n ∧ (p.map (point x)).leadingCoeff = c

variable {p : Param E} {n : ℕ} {c : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Fixed.step (h : Fixed p (n+1) c) :
    Fixed (derivative p) n (c*((n:ℝ)+1)) := by
  intro x
  rw [← derivative_map]
  obtain ⟨hd,hl⟩ := h x
  have e : (derivative (p.map (point x))).natDegree = n := by
    rw [natDegree_derivative,hd,Nat.add_sub_cancel]
  refine ⟨e,?_⟩
  rw [← coeff_natDegree,e,coeff_derivative,← hd,coeff_natDegree,hl]

def total (p : Param E) (n : ℕ) (x : E) :=
  ∑ i ∈ Finset.range n, ((point x (p.coeff i))^2 + 1)

omit [FiniteDimensional ℝ E] in
theorem total_poly (p : Param E) (n : ℕ) : IsPoly (total p n) := by
  induction n with
  | zero =>
    unfold total
    simp only [Finset.range_zero,Finset.sum_empty]
    exact .const 0
  | succ n ih =>
    have hi : IsPoly (fun x => point x (p.coeff n)) := (p.coeff n).property
    unfold total at *
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((hi.pow 2).add (.const 1))

omit [FiniteDimensional ℝ E] in
theorem total_nonneg (p : Param E) (n : ℕ) (x : E) : 0 ≤ total p n x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) zero_le_one

omit [FiniteDimensional ℝ E] in
theorem Fixed.enclosed (h : Fixed p n c) (hc : c ≠ 0) (x : E) {t : ℝ}
    (hz : value (point x) t p = 0) : |t| < total p n x * |c|⁻¹ + 1 := by
  obtain ⟨hd,hl⟩ := h x
  have ne : p.map (point x) ≠ 0 :=
    mt leadingCoeff_eq_zero.mpr (hl.trans_ne hc)
  have low := NNReal.coe_lt_coe.mpr (IsRoot.norm_lt_cauchyBound ne (a := t) hz)
  rw [coe_nnNorm,Real.norm_eq_abs,cauchyBound,NNReal.coe_add,NNReal.coe_one,
    NNReal.coe_div,hd,hl,coe_nnNorm,Real.norm_eq_abs,div_eq_mul_inv] at low
  apply low.trans_le
  refine add_le_add ?_ le_rfl
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (abs_nonneg c))
  let B : ℝ≥0 := ⟨total p n x,total_nonneg p n x⟩
  change _ ≤ (B : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [Finset.sup_le_iff]
  intro i hi
  rw [coeff_map]
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm,Real.norm_eq_abs]
  have he : |point x (p.coeff i)| ≤ (point x (p.coeff i))^2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (point x (p.coeff i) - 1),
      sq_nonneg (point x (p.coeff i) + 1),sq_nonneg (point x (p.coeff i))]
  exact he.trans (Finset.single_le_sum
    (f := fun j => (point x (p.coeff j))^2 + 1)
    (fun _ _ => add_nonneg (sq_nonneg _) zero_le_one) hi)

end
end StructureCompetition.ProjectionBands
