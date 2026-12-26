module

public import TensorFrontiers.TR10.Cubic.Verify.Obstruction
public import TensorFrontiers.TR10.Cubic.Instance.Count
public import TensorFrontiers.TR10.Cubic.Instance.Orientation
public import TensorFrontiers.TR10.Cubic.Instance.Neighborhood
public import TensorFrontiers.TR10.Cubic.Instance.Patches
public import TensorFrontiers.TR10.Cubic.Instance.Cliques
public import TensorFrontiers.TR10.Cubic.Instance.Closed
public import TensorFrontiers.TR10.Cubic.Instance.Pairing

/-! All geometric inputs, except the separately verified dual graph. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Instance


open Verify Normalize

def p := column face
def c := weight face

theorem signed : Upper.Circuits Upper.Check.θ face p c := circuits sorted

theorem complete : (∀ i t, t ∈ inc i ↔ p t i ≠ 0) ∧ ∀ i, (inc i).Nodup :=
  inc_sound signed scanned numInc

theorem geometric : Tetra p (space 1428) := by
  have hc := Graph.clique_spec (present signed) complete.1 neighborhood cliques
  exact tetra (by decide) sorted signed hc.1 hc.2

theorem localFacts (i : Fin 1428) (hi : i.val < 132) :
    Graph.PatchFacts p i (layer p i) (hood p i) :=
  Graph.patch_spec (present signed) complete.1 complete.2 neighborhood
    (fun _ => layer_iff) (fun _ => hood_iff) (patches i hi)

theorem periods (i : Fin 12)
    (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6) :
    (∑ u, Upper.Check.periodTerm face fInt i u) ≠ 0 := by
  rcases hi with h|h|h|h|h
  · exact h.symm ▸ seam0
  · exact h.symm ▸ seam1
  · exact h.symm ▸ seam2
  · exact h.symm ▸ seam3
  exact h.symm ▸ seam6

end TensorFrontiers.TR10.Cubic.Instance
