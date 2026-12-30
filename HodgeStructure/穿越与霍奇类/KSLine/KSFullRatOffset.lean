import KSFullRatLogs

namespace KSGram
open KSTorus Filter Topology
noncomputable section

theorem chooseOffset (P : M32) (i : Base) {z : P.Space} (e : P.exp z ∈ (P.chart i).source) :
    ∃ n, deck P n = P.chart i (P.exp z) - z :=
  (kernel P _).mp (by rw [map_sub,charts P _ e,sub_self])

def offset (P : M32) (i : Base) (z : P.Space) : Lattice := by
  classical
  exact if e : P.exp z ∈ (P.chart i).source then Classical.choose (chooseOffset P i e) else 0

theorem offsetAt (P : M32) (i : Base) {z : P.Space} (e : P.exp z ∈ (P.chart i).source) :
    z + deck P (offset P i z) = P.chart i (P.exp z) := by
  rw [offset,dite_eq_left e,Classical.choose_spec (chooseOffset _ _ e),add_sub_cancel]

theorem offsetLocal (P : M32) (i : Base) {z : P.Space} (e : P.exp z ∈ (P.chart i).source) :
    ∀ᶠ t in 𝓝 z, offset P i t = offset P i z := by
  filter_upwards [P.transition e,P.expContinuous.continuousAt.preimage_mem_nhds
        ((P.chart i).open_source.mem_nhds e)] with t ht a
  apply deckInjective P
  apply (add_right_injective t)
  dsimp only
  rw [offsetAt P i a,ht,←offsetAt P i e]
  abel

theorem offsetShift (P : M32) (i j : Base) {z : P.Space}
    (h : P.exp z ∈ overlap P i j) :
    offset P i z + shift P i j (P.exp z) = offset P j z := by
  apply deckInjective P
  apply (add_right_injective z)
  dsimp only
  rw [map_add,←add_assoc,offsetAt P i h.1,offsetAt P j h.2,shiftChart P i j h,add_sub_cancel]

theorem offsetDeck (P : M32) (i : Base) {z : P.Space}
    (h : P.exp z ∈ (P.chart i).source) (a : Lattice) :
    a + offset P i (z+deck P a) = offset P i z := by
  have e : P.exp (z+deck P a) ∈ (P.chart i).source := by rwa [deckTrivial]
  apply deckInjective P
  apply (add_right_injective z)
  dsimp only
  rw [map_add,←add_assoc,offsetAt P i e,offsetAt P i h,deckTrivial]

end
end KSGram
