module

public import LogRank.HaloFusion
public import Mathlib.Data.Nat.Choose.Basic

/-! Products of a fixed number of sign columns, with their square-free counting bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset
variable {X Y : Type}

def degree (f : X → Y → Bool) (d : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun w : Fin d → Y => fun i => ∏ k, Paths.signed f i (w k))

def count (r d : ℕ) : ℕ :=
  ∑ i ∈ (range (min d (r + 1) + 1)).filter (fun i => i % 2 = d % 2), (r + 1).choose i

end LogRank.Halo
