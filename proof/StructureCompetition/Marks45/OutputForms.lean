module

public import StructureCompetition.Marks45.Reduction
public import StructureCompetition.Marks45.PrefixForms

/-!
# Thirty-nine active coordinates for every multiplication table

NIL-PHYSICAL-44.md §1. These are actual multivariate polynomial
expressions. No extraction by an inverse power of τ occurs in the
definitions of model or shape.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open Formula

def zeroForm :=
  scalar (offsetVar 0)*twice nForm+nForm*mForm+readForm offsetVar

def oneForm :=
  let u := nTailForm slopeVar
  let w := mTailForm slopeVar
  scalar (slopeVar 0)*twice nForm+scalar 2*scalar (offsetVar 0)*nForm*u+nForm*w+
    u*mForm+twice mForm+readForm slopeVar

def twoForm :=
  let u := nTailForm slopeVar
  let w := mTailForm slopeVar
  scalar 2*scalar (slopeVar 0)*nForm*u+scalar (offsetVar 0)*twice u+u*w+scalar 2*mForm*w

def threeForm :=
  scalar (slopeVar 0)*twice (nTailForm slopeVar)+twice (mTailForm slopeVar)

def lowerForm :=
  zeroForm-scalar (lastVar true)*twoForm-scalar (lastVar false*lastVar true)*threeForm

def upperForm :=
  oneForm+scalar (lastVar false)*twoForm+scalar (lastVar false^2-lastVar true)*threeForm-
    scalar (sharedVar 8)*lowerForm

def outputForm :=
  upperForm*lowerForm+(scalar (sharedVar 9)*tForm+scalar (sharedVar 10)*hForm)

def model (s : TableEntries) (z : Chart) : Fin 39 → ℝ :=
  fun i => outputForm.slot (Physical45.slot i) s z

def shapeSlot (i : Fin 4) : ℕ := 16 - 4*i.val

def shape (s : TableEntries) (z : Chart) : Fin 4 → ℝ :=
  fun i => lowerForm.slot (shapeSlot i) s z

theorem lower_limit : lowerForm.limit = 20 := by rfl
theorem upper_limit : upperForm.limit = 24 := by rfl
theorem output_limit : outputForm.limit = 44 := by rfl

end
end StructureCompetition.Marks45
