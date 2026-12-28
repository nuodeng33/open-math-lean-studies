module

public import StructureCompetition.Marks45.Formula

/-!
# Formal table-independent expressions of the physical prefix

NIL-SECANT-44-CHECK.md §1. Coefficients use the same indices as the
actual quartic chart. The checks compare full polynomial expressions.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open Formula

def hForm : Formula :=
  twice quart + scalar (sharedVar 0)*lin*quart +
    scalar (sharedVar 3)*twice lin*quart + scalar (sharedVar 6)*thrice lin

def tForm : Formula :=
  thrice quart + lin*(scalar (sharedVar 1)*twice quart + scalar (sharedVar 2)*quart) +
    twice lin*(scalar (sharedVar 4)*twice quart + scalar (sharedVar 5)*quart) +
    thrice lin*(scalar (sharedVar 6+sharedVar 3*sharedVar 1+sharedVar 0*sharedVar 4-
      2*sharedVar 0*sharedVar 3)*quart + scalar (sharedVar 7))

def nTailForm (d : Fin 13 → Symbol) : Formula :=
  scalar (d 1)*quart+scalar (d 3)*lin+scalar (d 5)*twice lin

def mTailForm (d : Fin 13 → Symbol) : Formula :=
  scalar (MvPolynomial.C (1/2:ℝ))*(scalar (d 2)*quart+scalar (d 4)*lin+scalar (d 6)*twice lin)

def readForm (d : Fin 13 → Symbol) : Formula :=
  scalar (d 7)*tForm+scalar (d 8)*hForm+scalar (d 9)*quart+scalar (d 10)+
    scalar (d 11)*lin+scalar (d 12)*twice lin

def nForm := hForm+nTailForm offsetVar
def mForm := tForm+mTailForm offsetVar

variable (t U : ℝ[X]) (s : TableEntries) (z : Chart)

theorem hForm_eq : hForm.apply t U s z = H t U z.1 := by
  simp only [hForm,H,twice_apply,thrice_apply,Formula.add_apply,
    Formula.apply,specialize,sharedVar,MvPolynomial.eval_X,assign]

theorem tForm_eq : tForm.apply t U s z = T t U z.1 := by
  simp only [tForm,T,twice_apply,thrice_apply,Formula.add_apply,
    Formula.apply,specialize,sharedVar,map_mul,map_add,map_sub,map_ofNat,MvPolynomial.eval_X,assign]

end
end StructureCompetition.Marks45
