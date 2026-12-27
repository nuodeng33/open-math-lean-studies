module

public import StructureCompetition.Marks45.PrefixForms

/-!
# Interpreting both affine arm lines in ordinary polynomials

NIL-SECANT-44-CHECK.md §1. The intercepts of the arm inputs include
H and T, while the two slopes have zero coefficient on both of them.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open Formula

variable (t U : ℝ[X]) (s : TableEntries) (z : Chart)

theorem nTail_eq (d : Fin 13 → Symbol) :
    (nTailForm d).apply t U s z = shortN t U (fun i => specialize s z (d i)) := by
  simp only [nTailForm,shortN,twice_apply,Formula.add_apply,Formula.apply]

theorem mTail_eq (d : Fin 13 → Symbol) :
    (mTailForm d).apply t U s z = shortM t U (fun i => specialize s z (d i)) := by
  simp only [mTailForm,shortM,twice_apply,Formula.apply,
    specialize,MvPolynomial.eval_C]

theorem readForm_eq (d : Fin 13 → Symbol) :
    (readForm d).apply t U s z = readout t U z.1 (fun i => specialize s z (d i)) := by
  simp only [readForm,readout,twice_apply,Formula.add_apply,Formula.mul_apply,hForm_eq,tForm_eq]
  rfl

theorem offset_eq : (fun i => specialize s z (offsetVar i)) = z.2.1 := by
  funext i
  rw [specialize,offsetVar,MvPolynomial.eval_X]
  rfl

theorem slope_eq : (fun i => specialize s z (slopeVar i)) = z.2.2.1 := by
  funext i
  rw [specialize,slopeVar,MvPolynomial.eval_X]
  rfl

theorem nForm_eq : nForm.apply t U s z = N t U z.1 z.2.1 := by
  rw [nForm,Formula.add_apply,hForm_eq,nTail_eq,offset_eq,N]

theorem mForm_eq : mForm.apply t U s z = M t U z.1 z.2.1 := by
  rw [mForm,Formula.add_apply,tForm_eq,mTail_eq,offset_eq,M]

end
end StructureCompetition.Marks45
