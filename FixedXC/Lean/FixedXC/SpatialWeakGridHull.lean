module

public import FixedXC.SpatialWeakGridCover
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.FinCases

/-! Geometry of the lifted grid. The N² samples are exactly the
vertices. The affine span is three-dimensional as soon as N ≥ 3. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial.Grid

variable {N n t : ℕ}

def body (N : ℕ) := convexHull ℝ (Set.range (@point N))

theorem point_injective : Function.Injective (@point N) := by
  intro i j hi
  have h₁ : (i.1.val : ℝ) = j.1.val := congrArg (fun p : Point 3 => p 0) hi
  have h₂ : (i.2.val : ℝ) = j.2.val := congrArg (fun p : Point 3 => p 1) hi
  exact Prod.ext (Fin.ext (by exact_mod_cast h₁)) (Fin.ext (by exact_mod_cast h₂))

theorem above {x : Point 3} (hx : x ∈ body N) : x 0 ^ 2 + x 1 ^ 2 ≤ x 2 := by
  have hh : body N ⊆ {z : Point 3 | z 0 ^ 2 + z 1 ^ 2 ≤ z 2} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i,rfl⟩
      simp [point]
    intro x hx y hy a b ha hb hab
    have hsq : ConvexOn ℝ Set.univ (fun z : ℝ => z ^ 2) := even_two.convexOn_pow
    have hv (i : Fin 3) := hsq.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
    change (a*x 0+b*y 0)^2 + (a*x 1+b*y 1)^2 ≤ a*x 2+b*y 2
    apply (add_le_add (hv 0) (hv 1)).trans
    simp only [smul_eq_mul]
    rw [add_add_add_comm,← mul_add,← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact hh hx

theorem vertices : (body N).extremePoints ℝ = Set.range (@point N) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨i,rfl⟩
  rw [(convex_convexHull ℝ _).mem_extremePoints_iff_forall_add_sub]
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i),fun v hp hm => ?_⟩
  have h₁ : ((i.1.val:ℝ)+v 0)^2+((i.2.val:ℝ)+v 1)^2 ≤
      (i.1.val:ℝ)^2+(i.2.val:ℝ)^2+v 2 := above hp
  have h₂ : ((i.1.val:ℝ)-v 0)^2+((i.2.val:ℝ)-v 1)^2 ≤
      (i.1.val:ℝ)^2+(i.2.val:ℝ)^2-v 2 := above hm
  have hx : v 0 = 0 := by nlinarith only [h₁,h₂,sq_nonneg (v 1)]
  have hy : v 1 = 0 := by nlinarith only [h₁,h₂,sq_nonneg (v 0)]
  rw [hx,hy] at h₁ h₂
  have hz : v 2 = 0 := by linarith only [h₁,h₂]
  ext j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz

theorem vertex_count : ((body N).extremePoints ℝ).ncard = N*N := by
  rw [vertices,Set.ncard_range_of_injective point_injective]
  simp [Index]

theorem full (hN : 3 ≤ N) : affineSpan ℝ (body N) = ⊤ := by
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  let c : Fin N := ⟨2,by omega⟩
  let e : Fin 4 → Index N := ![(a,a),(b,a),(a,b),(c,a)]
  unfold body
  rw [affineSpan_convexHull]
  apply top_unique
  intro x _
  let z := (x 2 - x 0 - x 1)/2
  let w : Fin 4 → ℝ := ![1 - x 0 - x 1 + z,x 0 - 2*z,x 1,z]
  have hs : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_four]
    simp [w]
    ring
  have hx : (∑ i, w i • point (e i)) = x := by
    rw [Fin.sum_univ_four]
    ext j
    fin_cases j <;> simp [w,z,point,e,a,b,c] <;> ring
  have h := affineCombination_mem_affineSpan hs (point ∘ e)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at h
  simp only [Function.comp_apply] at h
  rw [hx] at h
  exact affineSpan_mono ℝ (Set.range_comp_subset_range e point) h

end FixedXC.Spatial.Grid
