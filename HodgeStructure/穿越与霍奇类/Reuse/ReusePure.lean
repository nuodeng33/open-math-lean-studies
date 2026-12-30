import ReuseSelect
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]


variable {I : Type*} [Fintype I]
open PiTensorProduct

def pure (K I : Type*) [Field K] (v : V) [Module K V] :
    PiTensorProduct K (fun _ : I => V) :=
  tprod K (fun _ => v)

def functional (f : I → Dual K V) :
    Dual K (PiTensorProduct K (fun _ : I => V)) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K I K).compLinearMap f)

theorem functional_eval (f : I → Dual K V) (v : V) :
    functional f (pure K I v) = ∏ i : I, f i v := by
  simp [pure, functional, PiTensorProduct.lift.tprod]

end Reuse
end
