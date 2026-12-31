import PanelFactor
import Mathlib.Algebra.Module.LinearMap.Defs

/-! Compact classes are a separate module with an extension map.
    The cap tests use vanishing inside that module. -/
namespace PanelCompact

open PanelBoundary PanelFactor
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem witness (D : Bounds) (x y z : R) (j : M →ₗ[R] R) (κ : M)
    (hy : y^(D.s+1) = 0) (hx : x^(D.v+1)*z = 0)
    (hj : j κ = y^(D.s-D.q)) (hc : y^(D.q+1) • κ = 0) :
    ∃ w : M, j w = series x y D.M * z ∧ (y-x) • w = 0 := by
  refine ⟨(x^(D.c-1)*z*series x y (D.q+1)) • κ,?_,?_⟩
  · rw [map_smul,hj,smul_eq_mul,exactCut x y D z hy hx,mul_comm]
  · have hv := D.degrees.2.2.2.2.2.2
    have eq :
        (y-x) * (x^(D.c-1)*z*series x y (D.q+1)) =
         x^(D.c-1)*z * y^(D.q+1) := by
      calc
        _ = (x^(D.c-1)*z) * ((y-x) * series x y (D.q+1)) := by ring
        _ = (x^(D.c-1)*z)*y^(D.q+1) - x^(D.c-1+(D.q+1))*z := by
          rw [linear,pow_add]; ring
        _ = _ := by rw [hv,hx,sub_zero]
    rw [← mul_smul,eq,mul_smul,hc,smul_zero]

theorem boundary (D : Bounds) (x y z : R) (j : M →ₗ[R] R) (κ : M)
    (hy : y^(D.s+1) = 0) (hx : x^(D.v+1)*z = 0)
    (hj : j κ = y^(D.s-D.q)) (hc : y^(D.q+1) • κ = 0)
    (codim capacity k bad : ℕ) (hroom : codim+D.e+1 ≤ capacity)
    (hrank : k+capacity < D.M+codim)
    (hs : bad ≤ D.s+(D.n-D.e-1)) :
    ∃ w : M, j w = series x y D.M * z ∧ (y-x) • w = 0 ∧
       k < D.s-D.q ∧ bad < D.right ∧
       ∀ i t, i < D.n-D.e → t ≤ D.s → i+t < D.right := by
  obtain ⟨w,hj',hw⟩ := witness D x y z j κ hy hx hj hc
  exact ⟨w,hj',hw,D.projection hroom hrank,D.survives bad hs,D.misses⟩

end PanelCompact
