module

public import StructureCompetition.SignedGluing.DirectionValues

/-!
# Bounds uniform down to vanishing relative separation

SIGNED-GLUING.md §3. Both visible factors have size at most six
times the scale. This is used before comparing products, so the
smallness of |b−a| need not be absorbed into an error term.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {r a b c : ℝ}

theorem Small.denom (h : Small r a b) (hc : |c| ≤ 1) :
    7/8 ≤ denomAt r c ∧ denomAt r c ≤ 9/8 := by
  have ht := mul_le_mul_of_nonneg_right (abs_le.mp hc).1 (sq_nonneg r)
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (sq_nonneg r)
  have hh := pow_le_pow_left₀ h.pos.le h.cap 2
  unfold denomAt
  constructor <;> linarith only [ht,hu,hh]

theorem Small.head (h : Small r a b) : 0 < 1/2+a*r^2 ∧ 1/2+a*r^2 ≤ 1 := by
  have ha := abs_le.mp (h.residue_le h.left)
  constructor <;> linarith only [ha.1,ha.2,h.cap]

theorem Small.ratio_bound (h : Small r a b) (hc : |c| ≤ 1) :
    |r/denomAt r c| ≤ 2*r := by
  have hd := (h.denom hc).1
  have hp : 0 < denomAt r c := by linarith only [hd]
  rw [abs_div,abs_of_pos hp,abs_of_pos h.pos,div_le_iff₀ hp]
  linarith only [h.pos,mul_le_mul_of_nonneg_left hd h.pos.le]

theorem Small.factor_bound (h : Small r a b) (hc : |c| ≤ 1) :
    ‖invariantFactors (1/2+a*r^2) r c‖ ≤ 6*r := by
  have hu := h.ratio_bound hc
  have hr := h.pos
  rw [invariantFactors,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  refine ⟨hu.trans (by linarith only [hr]),(abs_sub ..).trans ?_⟩
  have h₁ : |3/4+2*c| ≤ 3 := by
    have := abs_le.mp hc
    rw [abs_le]
    constructor <;> linarith
  have h₂ : |3/2*(1/2+a*r^2)| ≤ 3/2 := by
    rw [abs_le]
    constructor <;> linarith only [h.head.1,h.head.2]
  rw [abs_mul,abs_mul,abs_of_pos hr]
  linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,
    mul_le_mul h₂ hu (abs_nonneg _) (by norm_num)]

end
end StructureCompetition.SignedGluing
