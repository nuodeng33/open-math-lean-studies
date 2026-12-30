import StructureCompetition.FiniteCover
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_upper (x y : E) : ⟪x,y⟫ ≤ ‖x‖ * ‖y‖ := by
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
    (norm_inner_le_norm (𝕜 := ℝ) x y))

theorem chord (x y : E) (hx : x ∈ sphere (0:E) 1) (hy : y ∈ sphere (0:E) 1) :
    dist x y ^ 2 = 2 - 2 * ⟪x,y⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp hx,
    mem_sphere_zero_iff_norm.mp hy]
  ring

theorem unitMove {x y z : E} (hx : x ∈ sphere (0:E) 1) :
    ⟪x,y⟫ - ⟪x,z⟫ ≤ dist y z := by
  rw [← inner_sub_right, dist_eq_norm]
  simpa only [mem_sphere_zero_iff_norm.mp hx, one_mul] using inner_upper x (y-z)

theorem testHull {s : Set E} {a : ℝ} {x : E}
    (hx : x ∈ sphere (0:E) 1) (hb : closedBall (0:E) a ⊆ convexHull ℝ s)
    (ha : 0 ≤ a) : ∃ y ∈ s, a ≤ ⟪x,y⟫ := by
  by_contra! h
  have hl : IsLinearMap ℝ (fun y:E => ⟪x,y⟫) :=
    ⟨inner_add_right x, fun c y => real_inner_smul_right x y c⟩
  have ct := convex_halfSpace_lt hl a
  have sub : s ⊆ {y : E | ⟪x,y⟫ < a} := h
  have hm : a • x ∈ closedBall (0:E) a := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
      mem_sphere_zero_iff_norm.mp hx,mul_one]
  have hh : ⟪x, a • x⟫ < a := convexHull_min sub ct (hb hm)
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp hx,one_pow,mul_one,lt_self_iff_false] at hh

theorem hullFromTests [FiniteDimensional ℝ E] [Nontrivial E] {s : Set E}
    (hf : s.Finite) {a : ℝ} (h : ∀ x ∈ sphere (0:E) 1, ∃ y ∈ s, a ≤ ⟪x,y⟫) :
    closedBall (0:E) a ⊆ convexHull ℝ s := by
  intro z hz
  by_contra hn
  obtain ⟨f,c,hs,hc⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ s) (hf.isCompact_convexHull ℝ).isClosed hn
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have rep (w : E) : ⟪v,w⟫ = f w := InnerProductSpace.toDual_symm_apply
  have vv : v ≠ 0 := by
    intro hv
    obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (x:=(0:E)) |>.mpr (show (0:ℝ) ≤ 1 by norm_num)
    obtain ⟨y,hy,_⟩ := h x hx
    have hh := (hs y (subset_convexHull ℝ s hy)).trans hc
    rw [← rep, ← rep z, hv, inner_zero_left, inner_zero_left] at hh
    exact lt_irrefl _ hh
  have pos := norm_pos_iff.mpr vv
  have u : ‖v‖⁻¹ • v ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  obtain ⟨y,hy,hh⟩ := h _ u
  rw [real_inner_smul_left,le_inv_mul_iff₀ pos,rep] at hh
  have ha := (inner_upper v z).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hz) pos.le)
  rw [rep] at ha
  exact (not_lt_of_ge (ha.trans hh)) ((hs y (subset_convexHull ℝ s hy)).trans hc)

end
end SharedLift
