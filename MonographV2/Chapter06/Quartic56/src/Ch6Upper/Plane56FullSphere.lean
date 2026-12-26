import Ch6Upper.Plane56FullDensity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Distance to the original full image closure is homogeneous for
all real scalars. The exact-degree unit sphere has the same supremum
as the maximum on the compact full sphere. -/
namespace Ch6Upper.Plane56.ThinError
open Set Metric Filter Topology Polynomial MultiplicationBudget.DropUnion
open StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

variable {d m : ℕ}

theorem all_scales (a : ℝ) (ha : a ≠ 0) :
    a • completed (attainable m d) = completed (attainable m d) := by
  have closed (c : ℝ) (hc : c ≠ 0) :
      MapsTo (fun x : AvoidEucl (d+1) => c • x)
        (completed (attainable m d)) (completed (attainable m d)) := by
    have hm : MapsTo (fun x : AvoidEucl (d+1) => c • x)
        (lift (attainable m d)) (lift (attainable m d)) := by
      rintro x ⟨hn,V,hV,hp⟩
      change (make (c • avoidDecode x)).coeff d ≠ 0 ∧ Output initial m (make (c • avoidDecode x))
      rw [make_scale,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
      exact ⟨mul_ne_zero hc hn,V,hV,V.smul_mem c hp⟩
    exact hm.closure (continuous_const_smul c)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact closed a ha hx
  · intro y hy
    exact ⟨a⁻¹ • y,closed _ (inv_ne_zero ha) hy,smul_inv_smul₀ ha y⟩

theorem homogeneous_error (ne : (attainable m d).Nonempty) (hs : stable (attainable m d))
    (a : ℝ) (x : AvoidEucl (d+1)) :
    infDist (a • x) (completed (attainable m d)) =
      |a| * infDist x (completed (attainable m d)) := by
  by_cases ha : a = 0
  · rw [ha,zero_smul,abs_zero,zero_mul,infDist_zero_of_mem (origin ne hs)]
  · have h := infDist_smul₀ a (completed (attainable m d)) x
    rw [all_scales _ ha,Real.norm_eq_abs] at h
    exact h

def exact_sphere_values (m d : ℕ) := (fun x => infDist x (completed (attainable m d))) ''
  {x : AvoidEucl (d+1) | ‖x‖ = 1 ∧ x (Fin.last d) ≠ 0}

theorem exact_sphere_lub (ne : (attainable m d).Nonempty) (hs : stable (attainable m d)) :
    IsLUB (exact_sphere_values m d) (peak (completed (attainable m d))) := by
  let K := completed (attainable m d)
  obtain ⟨x,hx,he,hu⟩ := peak_attained K
  constructor
  · rintro _ ⟨y,⟨hy,_⟩,rfl⟩
    exact hu y hy
  · intro r hr
    have valid (y : AvoidEucl (d+1)) (hy : y (Fin.last d) ≠ 0) :
        infDist y K ≤ ‖y‖ * r := by
      have hn : y ≠ 0 := fun h => hy (by rw [h]; rfl)
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hn
      let u := ‖y‖⁻¹ • y
      have un : ‖u‖ = 1 := by
        rw [show u = ‖y‖⁻¹ • y from rfl,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
      have top : u (Fin.last d) ≠ 0 := mul_ne_zero (inv_ne_zero hpos.ne') hy
      have h : infDist u K ≤ r := hr ⟨u,⟨un,top⟩,rfl⟩
      have e : infDist (‖y‖ • u) K = ‖y‖ * infDist u K := by
        simpa only [abs_of_nonneg (norm_nonneg y)] using homogeneous_error ne hs ‖y‖ u
      rw [show ‖y‖ • u = y from smul_inv_smul₀ hpos.ne' y] at e
      exact e.trans_le (mul_le_mul_of_nonneg_left h hpos.le)
    have target : infDist x K ≤ ‖x‖ * r := by
      by_cases hit : x (Fin.last d) = 0
      · let f (t : ℝ) : AvoidEucl (d+1) := x + t • PiLp.single 2 (Fin.last d) 1
        have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
        have ht : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 x) := by
          have h := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
          simpa only [f,zero_smul,add_zero] using h
        have hc : IsClosed {y | infDist y K ≤ ‖y‖ * r} :=
          isClosed_le (lipschitz_infDist_pt _).continuous (continuous_norm.mul continuous_const)
        apply hc.mem_of_tendsto ht
        have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
        filter_upwards [hn] with t h
        apply valid
        simpa only [f,PiLp.add_apply,PiLp.smul_apply,PiLp.single_eq_same,hit,zero_add,
          smul_eq_mul,mul_one] using h
      · exact valid x hit
    rw [hx,one_mul,he] at target
    exact target

#print axioms all_scales
#print axioms homogeneous_error
#print axioms exact_sphere_lub
end
end Ch6Upper.Plane56.ThinError
