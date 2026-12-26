module

public import TensorFrontiers.TR10.Cubic.Instance.CheckedStep
public import TensorFrontiers.TR10.Cubic.Instance.CheckedEdges
public import TensorFrontiers.TR10.Cubic.Instance.CheckedTetra
public import TensorFrontiers.TR10.Cubic.Instance.CheckedVertex
public import TensorFrontiers.TR10.Cubic.Instance.CheckedWheel

/-! Assembly of the dual graph checks. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Instance

open Normalize.Sparse Normalize Finset

theorem concrete_dual
    {p : Fin 9215 → Fin 1428 → ℂ} {V : Submodule ℂ (Fin 1428 → ℂ)}
    (ht : Tetra p V)
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, face t j = i)
    (h2 : ∀ K : Finset (Fin 1428), K.card = 3 → (∃ t, K ⊆ supp (p t)) →
      (univ.filter fun u => K ⊆ supp (p u)).card = 2)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0) :
    DualData p ∧ Paired p ∧ Connected p :=
  data_of_checked dualG dualC dualD face inc ht hp h2 hinc
    dual_step dual_edges dual_tetra dual_vertex dual_wheel

end TensorFrontiers.TR10.Cubic.Instance
