module

public import FixedXC.FacetCount
public import FixedXC.Facets
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! The bounded formulation model and linear projections of finite nonempty
polytopes with a geometric facet budget have the same feasibility thresholds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open scoped Matrix

variable {d l m : ℕ} {P : Set (Point d)}

/-- A linear image of a polytope, counted by its actual relative facets.
The displayed vertices are distinct and exhaust the extreme points. -/
def HasGeometricExtension (P : Set (Point d)) (m : ℕ) : Prop :=
  ∃ (l t : ℕ) (p : Fin t → Point l) (π : Point l →ₗ[ℝ] Point d),
    0 < t ∧ Function.Injective p ∧
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
    facetCount (convexHull ℝ (Set.range p)) ≤ m ∧
    π '' convexHull ℝ (Set.range p) = P

/-- Re-express the original finite coordinate space using its Euclidean norm.
Both the linear equations and the linear projection are transported. -/
theorem HasExtendedFormulation.geometric (h : HasExtendedFormulation P m) :
    HasGeometricExtension P m := by
  obtain ⟨l, k, A, b, E, c, π, hne, hb, him⟩ := h
  let Q := {z : Fin l → ℝ | A *ᵥ z ≤ b ∧ E *ᵥ z = c}
  let e := EuclideanSpace.equiv (Fin l) ℝ
  let L : Point l →ₗ[ℝ] (Fin l → ℝ) := e.toLinearEquiv.toLinearMap
  let R := e ⁻¹' Q
  let S := ({c} : AffineSubspace ℝ (Fin k → ℝ)).comap (E.mulVecLin.comp L).toAffineMap
  let f (i : Fin m) := -((LinearMap.proj i).comp (A.mulVecLin.comp L))
  have hr : Presented R S f b := by
    intro x
    change (A *ᵥ e x ≤ b ∧ E *ᵥ e x = c) ↔
      (E *ᵥ e x ∈ ({c} : AffineSubspace ℝ (Fin k → ℝ)) ∧ ∀ i, 0 ≤ -(A *ᵥ e x) i + b i)
    rw [AffineSubspace.mem_singleton_iff, and_comm]
    apply and_congr_right
    intro _
    change (∀ i, (A *ᵥ e x) i ≤ b i) ↔ _
    apply forall_congr'
    intro i
    constructor <;> intro hi <;> linarith
  have hrne : R.Nonempty := Set.Nonempty.preimage (s := Q) hne e.surjective
  have hrb : Bornology.IsBounded R := by
    have hq : Bornology.IsBounded Q := hb
    apply (hq.isCompact_closure.image e.symm.continuous).isBounded.subset
    intro x hx
    exact ⟨e x, subset_closure hx, e.symm_apply_apply x⟩
  obtain ⟨t, p, ht, hi, he, hp⟩ := hr.vertices hrne hrb
  refine ⟨l, t, p, π.comp L, ht, hi, by rw [hp, he], ?_, ?_⟩
  · rw [hp]
    exact hr.facetCount_le
  · rw [hp]
    change (fun x ↦ π (e x)) '' (e ⁻¹' Q) = P
    rw [← Set.image_image, Set.image_preimage_eq Q e.surjective]
    exact him

theorem HasExtendedFormulation.linear_image {Q : Set (Point l)}
    (h : HasExtendedFormulation Q m) (π : Point l →ₗ[ℝ] Point d) :
    HasExtendedFormulation (π '' Q) m := by
  obtain ⟨u, k, A, b, E, c, L, hn, hb, rfl⟩ := h
  exact ⟨u, k, A, b, E, c, π.comp L, hn, hb, (Set.image_image π L _).symm⟩

theorem HasGeometricExtension.formulation (h : HasGeometricExtension P m) :
    ∃ k ≤ m, HasExtendedFormulation P k := by
  obtain ⟨l, t, p, π, ht, _, _, hm, rfl⟩ := h
  let _ : NeZero t := ⟨ht.ne'⟩
  obtain ⟨f, b, hp⟩ := presented_of_facet_count p rfl
  have hne := (Set.range_nonempty p).convexHull (𝕜 := ℝ)
  have hb := ((Set.finite_range p).isCompact_convexHull ℝ).isBounded
  exact ⟨_, hm, (presented_formulation hne hb hp).linear_image π⟩

/-- Agreement at each budget, without any full-dimensionality requirement. -/
theorem geometric_extension_iff :
    HasGeometricExtension P m ↔ ∃ k ≤ m, HasExtendedFormulation P k := by
  refine ⟨HasGeometricExtension.formulation, ?_⟩
  rintro ⟨k, hk, h⟩
  obtain ⟨l, t, p, π, ht, hi, he, hm, hπ⟩ := h.geometric
  exact ⟨l, t, p, π, ht, hi, he, hm.trans hk, hπ⟩

end FixedXC
