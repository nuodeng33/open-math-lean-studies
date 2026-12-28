module

public import StructureCompetition.SignedGluing.ChartMove

/-!
# Leaving the four numerical inputs unchanged

FIVE-JOINT.md §2. Only three rows change. Each coefficient
perturbation is multiplied by the same square B².
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P Q : Prefix} {q : Quad} {e r : ℝ}

theorem same_input (he : 0 ≤ e) (hu : |P.u-Q.u| * q.b^2 ≤ e)
    (hv : |P.v-Q.v| * q.b^2 ≤ e) (hh : |P.h-Q.h| * q.b^2 ≤ e) :
    RowClose e (sqRows P q) (sqRows Q q) := by
  have h (x u v : ℝ) (h : |u-v| * q.b^2 ≤ e) :
      |x-u*q.b*q.b-(x-v*q.b*q.b)| ≤ e := by
    rw [show x-u*q.b*q.b-(x-v*q.b*q.b) = -(u-v)*q.b^2 by ring,
      abs_mul,abs_neg,abs_sq]
    exact h
  refine ⟨?_,?_,?_,h _ _ _ hu,h _ _ _ hv,h _ _ _ hh⟩ <;>
    simpa only [sqRows,polar,sub_self,abs_zero] using he

theorem small_input (he : 0 ≤ e) (hB : r*q.b^2 ≤ 1) (hu : |P.u-Q.u| ≤ e*r)
    (hv : |P.v-Q.v| ≤ e*r) (hh : |P.h-Q.h| ≤ e*r) :
    RowClose e (sqRows P q) (sqRows Q q) := by
  have h (x : ℝ) (h : x ≤ e*r) : x*q.b^2 ≤ e := by
    apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_of_le_one_right he hB
  exact same_input he (h _ hu) (h _ hv) (h _ hh)

end
end StructureCompetition.SignedGluing
