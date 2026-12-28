module

public import StructureCompetition.SharedReadout.Angles
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Equal spherical zones

For any k unit normals there is a unit vector making an angle at least
π/(2k) with all their equators. Maximize the absolute product of the k
linear forms, then apply the one-dimensional comparison on great circles.
This is the equal-width case needed in SHARED-READOUT §1.
-/

@[expose] public section

namespace StructureCompetition.SharedReadout

open Real Set
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def arc (x y : E) (t : ℝ) := cos t • x + sin t • y

theorem norm_arc {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫ = 0) (t : ℝ) :
    ‖arc x y t‖ = 1 := by
  have h : ‖arc x y t‖^2 = 1 := by
    rw [arc,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
      norm_smul,norm_smul,hx,hy,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_one,mul_one,sq_abs,sq_abs]
    linarith [sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (arc x y t)]

theorem arc_inner (x y v : E) (t : ℝ) :
    ⟪v,arc x y t⟫ = ⟪v,x⟫*cos t + ⟪v,y⟫*sin t := by
  rw [arc,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

private theorem toward_zero {x v : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪v,x⟫ ∈ Ioo (0:ℝ) 1) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪x,y⟫ = 0 ∧ ⟪v,arc x y (arcsin ⟪v,x⟫)⟫ = 0 := by
  let a := ⟪v,x⟫
  let z := a • x - v
  let b := √(1-a^2)
  have h₀ : 0 < a := h.1
  have h₁ : a < 1 := h.2
  have hb : 0 < b := sqrt_pos.mpr (by nlinarith)
  have hsq : b^2 = 1-a^2 := sq_sqrt (by nlinarith)
  have hz : ‖z‖ = b := by
    have hnorm : ‖z‖^2 = 1-a^2 := by
      rw [show z = a • x - v from rfl,norm_sub_sq_real, norm_smul,hx,hv,
        real_inner_smul_left,real_inner_comm v x,Real.norm_eq_abs,abs_of_pos h₀]
      change _ - 2*(a*a) + _ = _
      ring
    nlinarith [norm_nonneg z]
  refine ⟨b⁻¹ • z, ?_, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),hz,inv_mul_cancel₀ hb.ne']
  · rw [real_inner_smul_right,show z = a • x-v from rfl,inner_sub_right,
       real_inner_smul_right,real_inner_self_eq_norm_sq,hx,real_inner_comm v x]
    change _ * (a * (1:ℝ)^2 - a) = 0
    ring
  · have hz' : ⟪v,z⟫ = -b^2 := by
      rw [show z = a • x-v from rfl, inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hv,hsq]
      change a*a-(1:ℝ)^2 = _
      ring
    rw [arc_inner,real_inner_smul_right,hz',cos_arcsin,
      sin_arcsin (by linarith [h.1]) h.2.le]
    change a*b + b⁻¹ * (-b^2) * a = 0
    field_simp
    ring

private theorem equator {x v : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (h : |⟪v,x⟫| ∈ Ioo (0:ℝ) 1) :
    ∃ y : E, ‖y‖ = 1 ∧ ⟪x,y⟫ = 0 ∧ ⟪v,arc x y (arcsin |⟪v,x⟫|)⟫ = 0 := by
  rcases le_total 0 ⟪v,x⟫ with hs|hs
  · rw [abs_of_nonneg hs] at h ⊢
    exact toward_zero hx hv h
  · have he : |⟪v,x⟫| = ⟪-v,x⟫ := by rw [abs_of_nonpos hs,inner_neg_left]
    rw [he] at h ⊢
    obtain ⟨y,hy,ho,hz⟩ := toward_zero hx ((norm_neg v).trans hv) h
    exact ⟨y,hy,ho,neg_eq_zero.mp ((inner_neg_left ..).symm.trans hz)⟩

variable [FiniteDimensional ℝ E]

private theorem maximal_product {k : ℕ} (hk : 0 < k)
    (v : Fin k → E) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ x : E, ‖x‖ = 1 ∧ (∏ i, ⟪v i,x⟫) ≠ 0 ∧
      ∀ z : E, ‖z‖ = 1 → |∏ i, ⟪v i,z⟫| ≤ |∏ i, ⟪v i,x⟫| := by
  obtain ⟨u,hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => innerₗ E (v i)) (fun i => ⟨v i, by
      change ⟪v i,v i⟫ ≠ 0
      rw [real_inner_self_eq_norm_sq,hv i]
      norm_num⟩)
  have hun : u ≠ 0 := fun h => hu ⟨0,hk⟩ (by rw [h,map_zero])
  let y := ‖u‖⁻¹ • u
  have hy : y ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hun
  have hn : (∏ i, ⟪v i,y⟫) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [show y = ‖u‖⁻¹ • u from rfl, real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hun)) (hu i)
  have hc : Continuous (fun z : E => |∏ i, ⟪v i,z⟫|) :=
    (continuous_finsetProd _ fun _ _ => continuous_const.inner continuous_id').abs
  obtain ⟨x,hx,ext⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn ⟨y,hy⟩ hc.continuousOn
  exact ⟨x,by simpa only [Metric.mem_sphere,dist_zero_right] using hx,
    abs_pos.mp ((abs_pos.mpr hn).trans_le (ext hy)),
    fun z hz => ext (by simpa only [Metric.mem_sphere,dist_zero_right] using hz)⟩

/-- A sharp simultaneous lower bound on k absolute inner products.
The extremizing vector lies in the original finite-dimensional space. -/
theorem equal_zones {k : ℕ} (hk : 0 < k) (v : Fin k → E) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ i, sin (radius k) ≤ |⟪v i,x⟫| := by
  obtain ⟨x,hx,hn,ext⟩ := maximal_product hk v hv
  refine ⟨x,hx,fun i => ?_⟩
  by_contra! h
  have hp := abs_pos.mpr (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _))
  have hl := h.trans_le (sin_le_one _)
  have hlt := (arcsin_lt_iff_lt_sin ⟨(by linarith),hl.le⟩
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (radius_pos hk).le,radius_le_half_pi hk⟩).mpr h
  obtain ⟨y,hy,ho,hz⟩ := equator hx (hv i) ⟨hp,hl⟩
  apply hlt.not_ge
  apply product_zero_bound hk (fun j => ⟪v j,x⟫) (fun j => ⟪v j,y⟫) hn _ (arcsin_pos.mpr hp)
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact (arc_inner x y (v i) _).symm.trans hz
  · intro t
    simpa only [arc_inner] using ext _ (norm_arc hx hy ho t)

end

end StructureCompetition.SharedReadout
