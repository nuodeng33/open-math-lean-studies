module

public import StructureCompetition.SignedGluing.Ratio

/-!
# A chart on the square image and its inverse

FIVE-JOINT.md (2) and SIGNED-GLUING.md (5). The first three rows
are the full entries, without the factors of one half in Entry.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def sqRows (P : Prefix) (q : Quad) : Rows := polar P.u P.v P.h q q

def chartRows (P : Prefix) (A C₁ D s : ℝ) : Rows :=
  ⟨A^2*s,A*(P.u+C₁*s),A*(P.v+D*s),C₁,D,
    (P.v*C₁+P.u*D)/2-residue P/s+C₁*D*s/2⟩

def param (P : Prefix) (A B C₁ D : ℝ) : Quad :=
  ⟨A/B,B,(P.u*B+C₁/B)/2,(P.v*B+D/B)/2⟩

variable (P : Prefix)

theorem chart_square (A C₁ D : ℝ) {B : ℝ} (hB : B ≠ 0) :
    sqRows P (param P A B C₁ D) = chartRows P A C₁ D (1/B^2) := by
  simp only [sqRows,polar,param,chartRows,residue]
  congr 1 <;> field_simp <;> ring

theorem recast_square {q : Quad} (hB : q.b ≠ 0) :
    sqRows P q = chartRows P (q.a*q.b) (sqRows P q).x (sqRows P q).y (1/q.b^2) := by
  rw [← chart_square P _ _ _ hB]
  congr 1
  cases q with
  | mk a b c d =>
    change b ≠ 0 at hB
    simp only [param,sqRows,polar,mul_div_cancel_right₀ _ hB]
    congr 1 <;> field_simp <;> ring

theorem realize_chart (A C₁ D : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ q : Quad, sqRows P q = chartRows P A C₁ D s := by
  have hp := Real.sqrt_pos.mpr hs
  refine ⟨param P A (1/√s) C₁ D,?_⟩
  rw [chart_square _ _ _ _ (by positivity),div_pow,one_pow,Real.sq_sqrt hs.le,one_div_one_div]

end
end StructureCompetition.SignedGluing
