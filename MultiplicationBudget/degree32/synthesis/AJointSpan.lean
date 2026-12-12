import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MF25.AJointSpan

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} {L : V →ₗ[K] V}

/-- Only the invariant space needs to be finite-dimensional. -/
theorem invariant_preimage [FiniteDimensional K W]
    (hi : Function.Injective L) (hs : ∀ y ∈ W, L y ∈ W)
    {x : V} (hx : x ∈ W) : ∃ y ∈ W, L y = x := by
  have hr : Function.Injective (L.restrict hs) := by
    intro u v huv
    exact Subtype.ext (hi (congrArg Subtype.val huv))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hr ⟨x, hx⟩
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

theorem preimage_mem [FiniteDimensional K W]
    (hi : Function.Injective L) (hs : ∀ y ∈ W, L y ∈ W)
    {x z : V} (hx : x ∈ W) (hz : L z = x) : z ∈ W := by
  obtain ⟨y, hy, he⟩ := invariant_preimage hi hs hx
  rwa [hi (hz.trans he.symm)]

theorem span_bound {ι : Type*} [Fintype ι] (v : ι → V)
    (hw : W = Submodule.span K (Set.range v)) :
    Module.finrank K W ≤ Fintype.card ι := by
  subst W
  exact finrank_range_le_card (R := K) v

/-- Both the original vectors and their inverse images stay in a space
of dimension at most 149, with no independence assumption on the list. -/
theorem span_149 (v : Fin 149 → V) (hw : W = Submodule.span K (Set.range v))
    (hi : Function.Injective L) (hs : ∀ y ∈ W, L y ∈ W) :
    Module.finrank K W ≤ 149 ∧ ∀ z : V, L z ∈ W ↔ z ∈ W := by
  refine ⟨by simpa using span_bound v hw, ?_⟩
  subst W
  letI := FiniteDimensional.span_of_finite K (Set.finite_range v)
  intro z
  exact ⟨fun hx => preimage_mem hi hs hx rfl, hs z⟩

#print axioms invariant_preimage
#print axioms preimage_mem
#print axioms span_bound
#print axioms span_149

end MF25.AJointSpan
