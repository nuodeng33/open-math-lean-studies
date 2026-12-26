module

public import SignBudget.CompilerCore
public import SignBudget.Concrete
public import Mathlib.Topology.ContinuousMap.Compact

/-!
The real parameter space retains all padded rows of the MF-01 compiler.
A slot set to zero still belongs to the same graph. No multiplication
of two input-dependent registers is added by specializing a slot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget SignBudget.Pencil SignBudget.Pencil.Compiler

namespace SignCompetition

abbrev Params (m : ℕ) := Fin (width m) → ℝ

def program (m : ℕ) (z : Params m) : Poly :=
  readout X (weights (slots m z)) m

theorem program_feasible (m : ℕ) (z : Params m) : Feasible m (program m z) :=
  readout_feasible _ _

theorem program_encode (m : ℕ) (c : ℕ → ℕ → ℝ) :
    program m (encode m c) = readout X (weights c) m := by
  have hs : weights (slots m (encode m c)) = slots m (encode m (weights c)) := by
    funext j i
    simp only [Compiler.weights, row, slots]
    split <;> simp [encode, Compiler.weights, row]
  rw [program, hs, readout_encode]

theorem compile {m : ℕ} {p : Poly} (hp : Feasible m p) :
    ∃ z : Params m, program m z = p := by
  obtain ⟨c, hc⟩ := readout_complete hp
  exact ⟨encode m c, (program_encode m c).trans hc⟩

theorem program_range (m : ℕ) : range (program m) = {p | Feasible m p} :=
  Set.ext fun _ => ⟨by rintro ⟨z, rfl⟩; exact program_feasible m z, compile⟩

/-- Equality at every target and tolerance, before taking any infimum. -/
theorem program_errors (m : ℕ) (δ : ℝ) :
    {ε | ∃ z : Params m, Fits (program m z) δ ε} = errors m δ := by
  ext ε
  constructor
  · rintro ⟨z, h⟩
    exact ⟨_, program_feasible m z, h⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨z, rfl⟩ := compile hp
    exact ⟨z, h⟩

/-- Even an arbitrary indexed family of witnesses compiles into one graph.
This quantifier does not assert continuity of a choice of weights. -/
theorem compile_family {I : Type*} {m : ℕ} (p : I → Poly)
    (hp : ∀ i, Feasible m (p i)) :
    ∃ z : I → Params m, ∀ i, program m (z i) = p i :=
  Classical.axiomOfChoice (fun i => compile (hp i))

end SignCompetition
