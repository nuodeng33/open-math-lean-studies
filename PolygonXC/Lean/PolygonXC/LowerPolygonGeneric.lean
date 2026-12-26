module

public import PolygonXC.LowerPolygon
public import PolygonXC.LowerGeneric

/-!
# Convex polygons with fully independent coordinates

These examples use the original definitions of convexity, bounded linear extended
formulation and extension complexity. The parabolic examples remain available from
`PolygonXC.LowerPolygon` without this generic construction.
-/

@[expose] public section
set_option autoImplicit false

open scoped EuclideanGeometry
open EuclideanGeometry PolygonExtensionComplexity

namespace PolygonXC

/-- A generic polygon giving the stronger lower bound for every extension. -/
theorem generic_polygon_ef_lower_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
      AlgebraicIndependent ℚ (fun a : Fin n × Fin 2 ↦ p a.1 a.2) ∧
      (∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ) ∧
      ∀ m, HasExtendedFormulation (convexHull ℝ (Set.range p)) m → 8 * n ≤ (m + 3) ^ 2 := by
  obtain ⟨p, hc, hi, hv⟩ := generic_chain_exists n
  exact ⟨p, chain_isConvexPolygon p hc, hi, hv, fun _ ↦ generic_ef_lower p hi hv⟩

/-- Matching the original polygon predicate, for each size there is a polygon of
extension complexity at least `2 √(2n) - 3`. -/
theorem generic_polygon_xc_lower_exists (n : ℕ) :
    ∃ p : Fin n → ℝ², IsConvexPolygon p ∧
      8 * n ≤ (extensionComplexity (convexHull ℝ (Set.range p)) + 3) ^ 2 := by
  obtain ⟨p, hp, hi, hv, _⟩ := generic_polygon_ef_lower_exists n
  exact ⟨p, hp, generic_xc_lower p hi hv⟩

end PolygonXC
