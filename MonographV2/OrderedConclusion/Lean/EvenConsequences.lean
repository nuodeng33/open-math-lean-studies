import Ch4.Filling
import Ch4.LiteralSphere
import Ch4.GenericB

/-! Fiber counts with a common exceptional polynomial and the two concrete sphere tests. -/
namespace MultiplicationBudget.DropUnion
open OrderedB ReflectionB MvPolynomial CategoryTheory AlgebraicTopology
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 3600000

def CommonEvenCounts : Prop :=
  ∃ p : MP 33, p ≠ 0 ∧ IsOpen {x : Slots ℝ | aeval x p ≠ 0} ∧
    Dense {x : Slots ℝ | aeval x p ≠ 0} ∧
    (∀ y : Slots ℂ, aeval y p ≠ 0 →
      Finite (Fiber y) ∧ Nat.card (Fiber y) = OrderedB.N ∧ Even (Nat.card (Fiber y))) ∧
    (∀ x : Slots ℝ, aeval x p ≠ 0 →
      Finite (Fiber x) ∧ Even (Nat.card (Fiber x)))

theorem common_even_counts_of_degree (he : Even OrderedB.N) : CommonEvenCounts := by
  obtain ⟨p, hp, h⟩ := generic_degree
  refine ⟨p, hp, (rational_dense hp).1, (rational_dense hp).2, ?_, ?_⟩
  · intro y hy
    obtain ⟨hf, hc⟩ := h y hy
    exact ⟨hf, hc, hc.symm ▸ he⟩
  intro x hx
  have hh : aeval (up x) p ≠ 0 := by
    rw [up, ← Ultra.natural_eval]
    exact fun e => hx (Complex.ofReal_injective (e.trans (map_zero Complex.ofRealHom).symm))
  obtain ⟨_, hf, _, hpar⟩ := (h _ hh).elim from_geometric
  exact ⟨hf, Nat.even_iff.mpr (hpar.trans (Nat.even_iff.mp he))⟩

theorem no_common_odd_counts_of_degree (he : Even OrderedB.N) :
    ¬OddComplexDegree ∧ ¬CommonOddCounts :=
  ⟨fun h => (Nat.not_even_iff_odd.mpr (odd_complex_degree_iff.mp h)) he,
    fun h => (Nat.not_even_iff_odd.mpr (common_odd_counts_iff.mp h)) he⟩

theorem framed_injective_of_degree (he : Even OrderedB.N) :
    Function.Injective (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom :=
  framed_no_fill_iff.mp (even_obstruction he).1

theorem no_standard_extension_of_degree (he : Even OrderedB.N) :
    ¬∃ F : C(Prop47Disk25, OmegaUnion), ∀ u : DegreeDrop.Unit24,
      F (boundaryInclusion u) =
        includeProjective (DegreeDrop.doubleCover (DegreeDrop.sphereHomeo u)) :=
  fun h => (even_obstruction he).2 (unframed_iff_standard.mpr h)

#print axioms common_even_counts_of_degree
#print axioms no_common_odd_counts_of_degree
#print axioms framed_injective_of_degree
#print axioms no_standard_extension_of_degree
end
end MultiplicationBudget.DropUnion
