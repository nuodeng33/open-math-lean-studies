import ActualSphereDomain
import CapMiddle

/-! Identify the precise sphere complement with all lifted bands, including both poles. -/
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Bands
noncomputable section

theorem lifted_eq_off_walls (r : ℝ) (hr : 0 < r) (W : Fin 35 → Set Slice3)
    (G : Fin 35 → circleSet 1 → ℝ)
    (hw : ∀ t z s, longitudePoint r z s ∈ W t ↔ s = G t z)
    (hnp : ∀ t x, x ∈ W t → 0 < (x 1)^2 + (x 2)^2) :
    Cylinder.liftedDomain r (bandSet G) (.inl true) (.inl false) = sphereOffWalls W r := by
  rw [Cylinder.liftedDomain, Cylinder.liftPart_cover, band_covers]
  exact (graph_sphere_domain r hr W G hw hnp).symm

#print axioms lifted_eq_off_walls
end
end Chapter10.WeakJacobian.Paper.Pert
