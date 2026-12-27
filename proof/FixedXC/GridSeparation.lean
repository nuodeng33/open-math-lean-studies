module

public import FixedXC.GridUpper
public import FixedXC.GridLower
public import FixedXC.SpatialWeakGridHull

/-! The paraboloid grid separates unrestricted lift complexity from the number of signed endpoint charts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

namespace Spatial.Grid

variable {N k : ℕ}

theorem grid_upper (e : Fin (N*N) ≃ Index N) (hN : 2 ≤ N) :
    HasExtendedFormulation (convexHull ℝ (Set.range (point ∘ e))) (4*Nat.clog 2 N) := by
  have ht : N ≤ 2^Nat.clog 2 N := Nat.le_pow_clog (by decide : 1 < 2) _
  have hk : 0 < Nat.clog 2 N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ht
    omega
  have hn : 0 < N := by omega
  exact formulation_of_test_width (Nat.mul_pos hn hn) _ (grid_width e hn hk ht)

/-- A family with exponentially many endpoint charts in the size
of an unrestricted linear extension. The lower bound is on chart
number even if the signed model can be chosen independently per chart. -/
theorem separation (hk : 0 < k) (e : Fin (2^k*2^k) ≃ Index (2^k)) :
    let p := point ∘ e
    let P := convexHull ℝ (Set.range p)
    2*k ≤ extensionComplexity P ∧ extensionComplexity P ≤ 4*k ∧
    HasGeometricExtension P (4*k) ∧
    WeakCharts (testColumn p) (2^k) ∧
    ∀ t, EndCharts (testColumn p) t → 2^k ≤ 12*t := by
  have hn : 0 < (2 : ℕ)^k := by positivity
  have ht := grid_width e hn hk le_rfl
  have hu := formulation_of_test_width (Nat.mul_pos hn hn) (point ∘ e) ht
  have hl := vertex_lower e (minimal_formulation (Nat.mul_pos hn hn) _)
  have hl' := (show (2:ℕ)^(2*k) = 2^k*2^k by rw [two_mul,pow_add]).trans_le hl
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl',extensionComplexity_le hu,
    geometric_extension_iff.mpr ⟨_,le_rfl,hu⟩,weak_upper e.bijective,fun _ => end_lower e.surjective⟩

/-- In particular there are genuine three-dimensional examples, with
exactly 4^k extreme points for every k at least two. -/
theorem separation_full (hk : 2 ≤ k) :
    let P := body (2^k)
    affineSpan ℝ P = ⊤ ∧ (P.extremePoints ℝ).ncard = 4^k ∧
    2*k ≤ extensionComplexity P ∧ extensionComplexity P ≤ 4*k ∧
    HasGeometricExtension P (4*k) ∧
    ∃ p : Fin (2^k*2^k) → Point 3, Function.Injective p ∧
      Set.range p = P.extremePoints ℝ ∧ WeakCharts (testColumn p) (2^k) ∧
      ∀ t, EndCharts (testColumn p) t → 2^k ≤ 12*t := by
  let e := (@finProdFinEquiv (2^k) (2^k)).symm
  have hh : Set.range (point ∘ e) = Set.range (@point (2^k)) := e.surjective.range_comp point
  obtain ⟨hl,hu,hg,hw,ht⟩ := separation (by omega : 0 < k) e
  rw [hh] at hl hu hg
  have hn : 3 ≤ (2:ℕ)^k := (show 3 ≤ (2:ℕ)^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) hk)
  refine ⟨full hn,?_,hl,hu,hg,_,point_injective.comp e.injective,hh.trans vertices.symm,hw,ht⟩
  rw [vertex_count,←mul_pow]
  rfl

end Spatial.Grid

end FixedXC
