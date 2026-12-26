module

public import TensorFrontiers.TR10.Cubic.Normalize
public import TensorFrontiers.TR10.Cubic.Compress

/-! Adjoin a new, independent unit cube to a cubic with isolated limiting square directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Stability

open Cubic

variable {ι κ : Type}

def addOne (T : Cube ι) : Cube (ι ⊕ Unit)
  | .inl i, .inl j, .inl k => T i j k
  | .inr _, .inr _, .inr _ => 1
  | _, _, _ => 0

def extendPoints (p : κ → ι → ℂ) : (κ ⊕ Unit) → ι ⊕ Unit → ℂ
  | .inl t, .inl i => p t i
  | .inr _, .inr _ => 1
  | _, _ => 0

def extendWeights (c : κ → ℂ) : κ ⊕ Unit → ℂ :=
  Sum.elim c (fun _ => 0)

end TensorFrontiers.TR10.Stability
