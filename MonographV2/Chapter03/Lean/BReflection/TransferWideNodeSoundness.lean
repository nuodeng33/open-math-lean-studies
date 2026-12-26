module
public import BReflection.TransferWideChunkSoundness

/-!
The handoff contains consumers of this interface and the underlying segment
checker, with no standalone source of TransferNodeSoundness. We rederive
the single-node interface from that checker. A node is sound over all
commutative rings of characteristic dividing p, including the quotient
by the original ideal, so nilpotent directions are retained.
-/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide

def NodeZeroSound (p n uFuel : ℕ) (raws : List ℕ) (r : ℕ) : Prop :=
  SegmentZeroSound p n uFuel raws [unpackSPoly uFuel r]

theorem node_orig (p n uFuel : ℕ) (raws : List ℕ) (r : ℕ)
    (hr : r ∈ raws) : NodeZeroSound p n uFuel raws r := by
  intro A _ _ x h P hP
  obtain rfl := List.mem_singleton.mp hP
  exact h r hr

theorem nodes_sound (p n uFuel : ℕ) (raws deps : List ℕ)
    (h : ∀ r ∈ deps, NodeZeroSound p n uFuel raws r) :
    SegmentZeroSound p n uFuel raws (deps.map (unpackSPoly uFuel)) := by
  intro A _ hp x horig P hP
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hP
  exact h r hr hp x horig _ (List.mem_singleton.mpr rfl)

theorem node_compact (p n uFuel mFuel : ℕ) (raws deps : List ℕ) (r : ℕ)
    (cs : List (ℕ × ℕ)) (h : ∀ s ∈ deps, NodeZeroSound p n uFuel raws s)
    (hc : spolyCombMod p n uFuel mFuel (deps.map (unpackSPoly uFuel)) cs =
      some (unpackSPoly uFuel r)) : NodeZeroSound p n uFuel raws r := by
  intro A _ hp x horig P hP
  obtain rfl := List.mem_singleton.mp hP
  exact evalSPoly_combMod_zero hp n uFuel mFuel x _
    (nodes_sound p n uFuel raws deps h hp x horig) cs _ hc

#print axioms node_orig
#print axioms nodes_sound
#print axioms node_compact
end MultiplicationBudget.BReflection.TransferWide
