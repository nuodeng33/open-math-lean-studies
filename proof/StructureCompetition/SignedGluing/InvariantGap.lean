module

public import StructureCompetition.SignedGluing.FactorEstimates

/-!
# Exact separation of the two endpoint invariants

SIGNED-GLUING.md §3. The difference factors as (b−a)r² times a
positive quantity bounded below by one, without passing to a limit.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def gapRatio (h r a b : ℝ) :=
  (2-3/2*r^2)/(denomAt r a*denomAt r b) +
    3*h*r^2*(denomAt r a+denomAt r b)/(denomAt r a*denomAt r b)^2

variable {r a b : ℝ}

theorem Small.den_pos (h : Small r a b) {c : ℝ} (hc : |c| ≤ 1) : 0 < denomAt r c :=
  (by norm_num : (0:ℝ)<7/8).trans_le (h.denom hc).1

theorem Small.gap_formula (h : Small r a b) (k : ℝ) :
    invariant (invariantFactors k r b)-invariant (invariantFactors k r a) =
      (b-a)*r^2*gapRatio k r a b := by
  have ha := h.den_pos h.left
  have hb := h.den_pos h.right
  simp only [invariant,invariantFactors,gapRatio]
  field_simp
  unfold denomAt
  ring

theorem Small.ratio_one (h : Small r a b) : 1 ≤ gapRatio (1/2+a*r^2) r a b := by
  have ha := h.den_pos h.left
  have hb := h.den_pos h.right
  have hp := h.head.1
  unfold gapRatio
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [le_div_iff₀ (mul_pos ha hb)]
  have hu := mul_le_mul (h.denom h.left).2 (h.denom h.right).2 hb.le (by norm_num)
  have hh := pow_le_pow_left₀ h.pos.le h.cap 2
  linarith only [hu,hh]

theorem Small.separation (h : Small r a b) :
    |b-a| * r^2 ≤ |invariant (value (signedPanel r a b) 1)-
      invariant (value (signedPanel r a b) (-1))| := by
  obtain ⟨hl,hr⟩ := endpoint_values r a b
  rw [hl,hr,h.gap_formula,abs_mul,abs_mul,abs_sq,
    abs_of_nonneg (zero_le_one.trans h.ratio_one)]
  exact le_mul_of_one_le_right (by positivity) h.ratio_one

end
end StructureCompetition.SignedGluing
