module
public import NineRecover
public import OrderedB.FunctionField
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Apply the same polynomial wire to a ring of differentiable functions.
Both top directions are left unnormalized. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

abbrev Full := Slots ℝ

def ordered (g : Full) := vec (raw g)

def functions : Subring (Full → ℝ) where
  carrier := {f | Differentiable ℝ f}
  zero_mem' := differentiable_const _
  one_mem' := differentiable_const _
  add_mem' := fun {_ _} a b => Differentiable.add a b
  neg_mem' := fun {_} a => Differentiable.neg a
  mul_mem' := fun {_ _} a b => Differentiable.mul a b

theorem ordered_differentiable : Differentiable ℝ ordered := by
  let u : Slots functions := fun i =>
    ⟨fun g => g i, (ContinuousLinearMap.proj i : Full →L[ℝ] ℝ).differentiable⟩
  apply differentiable_pi.mpr
  intro i
  have he : (fun g => ordered g i) = (vec (raw u) i).val := by
    funext g
    let atG : functions →+* ℝ := (Pi.evalRingHom _ g).comp functions.subtype
    exact (congrFun (OrderedB.map_vec atG u) i).symm
  rw [he]
  exact (vec (raw u) i).property

#print axioms ordered_differentiable
end
end MultiplicationBudget.Nine
