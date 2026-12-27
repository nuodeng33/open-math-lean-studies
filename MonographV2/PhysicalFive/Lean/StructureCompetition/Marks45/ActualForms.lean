module

public import StructureCompetition.Marks45.CubicForms

/-!
# Specialization of the interpolated factors and their product

NIL-PHYSICAL-44.md §1. These identities precede evaluation of the
multiplication table. They hold for any two ordinary polynomial inputs.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open Formula

variable (t U : ℝ[X]) (s : TableEntries) (z : Chart)

theorem lowerForm_eq : lowerForm.apply t U s z = G t U z := by
  simp only [lowerForm,G,Formula.sub_apply,Formula.mul_apply,zeroForm_eq,twoForm_eq,
    threeForm_eq,scalar_apply,specialize,lastVar,MvPolynomial.eval_X,map_mul,assign]

theorem upperForm_eq : upperForm.apply t U s z = F t U z := by
  simp only [upperForm,F,Formula.sub_apply,Formula.add_apply,Formula.mul_apply,oneForm_eq,
    twoForm_eq,threeForm_eq,lowerForm_eq,scalar_apply,specialize,lastVar,sharedVar,
    MvPolynomial.eval_X,map_pow,map_sub,assign]

theorem outputForm_eq : outputForm.apply t U s z = output t U z := by
  simp only [outputForm,output,freePart,Formula.add_apply,Formula.mul_apply,
    upperForm_eq,lowerForm_eq,hForm_eq,tForm_eq,scalar_apply,specialize,sharedVar,
    MvPolynomial.eval_X,assign]

end
end StructureCompetition.Marks45
