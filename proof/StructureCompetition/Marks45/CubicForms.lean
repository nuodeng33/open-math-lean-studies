module

public import StructureCompetition.Marks45.OutputForms
public import StructureCompetition.Marks45.ArmForms

/-!
# Specializing each coefficient of the reciprocal cubic

NIL-SECANT-44-CHECK.md §1. From the formal expressions, recover
the four ordinary coefficients P₀ through P₃ exactly.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open Formula

variable (t U : ℝ[X]) (s : TableEntries) (z : Chart)

theorem scalar_apply (p : Symbol) :
    (scalar p).apply t U s z = C (specialize s z p) := rfl

theorem zeroForm_eq : zeroForm.apply t U s z = P₀ t U z := by
  simp only [zeroForm,P₀,Formula.add_apply,Formula.mul_apply,twice_apply,
    nForm_eq,mForm_eq,readForm_eq,offset_eq,scalar_apply]
  rw [congrFun (offset_eq s z) 0]

theorem oneForm_eq : oneForm.apply t U s z = P₁ t U z := by
  simp only [oneForm,P₁,Formula.add_apply,Formula.mul_apply,twice_apply,nForm_eq,
    mForm_eq,nTail_eq,mTail_eq,readForm_eq,slope_eq,scalar_apply,map_ofNat]
  rw [congrFun (offset_eq s z) 0,congrFun (slope_eq s z) 0]

theorem twoForm_eq : twoForm.apply t U s z = P₂ t U z := by
  simp only [twoForm,P₂,Formula.add_apply,Formula.mul_apply,twice_apply,nForm_eq,
    mForm_eq,nTail_eq,mTail_eq,slope_eq,scalar_apply,map_ofNat]
  rw [congrFun (offset_eq s z) 0,congrFun (slope_eq s z) 0]

theorem threeForm_eq : threeForm.apply t U s z = P₃ t U z := by
  simp only [threeForm,P₃,Formula.add_apply,Formula.mul_apply,twice_apply,
    nTail_eq,mTail_eq,slope_eq,scalar_apply]
  rw [congrFun (slope_eq s z) 0]

end
end StructureCompetition.Marks45
