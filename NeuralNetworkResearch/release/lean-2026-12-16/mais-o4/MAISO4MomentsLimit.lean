import MAISO4Profile
/-! # Fixed-law third moment for the winning singleton -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q : ℝ}

theorem sum_cube (hq : 0 ≤ q) (hu : q ≤ 1) :
    (mean q fun x y => (x+y)^3) = q/2+q^2 := by
  letI := coordinateLaw_probability (s:=1-q) (sub_nonneg.mpr hu) (sub_le_self _ hq)
  have he (x : ℝ) : (∫ y, (x+y)^3 ∂coordinateLaw (1-q)) =
      x^3 + (3*q/2)*x^2 + q*x^1 + q/4 := by
    simp_rw [show ∀ y : ℝ, (x+y)^3 = x^3+3*x^2*y^1+3*x*y^2+y^3 from fun _ => by ring]
    rw [integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
      integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
      integral_add (integrable_const _) (coordinate_integrable _ (by fun_prop)),
      integral_const_mul,integral_const_mul,integral_const,mixed_power hq hu 1 (by decide),
      mixed_power hq hu 2 (by decide),mixed_power hq hu 3 (by decide)]
    norm_num
    ring
  unfold mean
  simp_rw [he]
  rw [integral_add (coordinate_integrable _ (by fun_prop)) (integrable_const _),
    integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_add (coordinate_integrable _ (by fun_prop)) (coordinate_integrable _ (by fun_prop)),
    integral_const_mul,integral_const_mul,integral_const,mixed_power hq hu 1 (by decide),
    mixed_power hq hu 2 (by decide),mixed_power hq hu 3 (by decide)]
  norm_num
  ring

theorem cube_control {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    0 ≤ (min (-1*y+(-1*x+z)) 0)^3 + (x+y)^3 ∧
    (min (-1*y+(-1*x+z)) 0)^3 + (x+y)^3 ≤ 12*z := by
  let w := min (-1*y+(-1*x+z)) 0
  have h₁ : -(x+y) ≤ w := le_min (by linarith) (by linarith [hx.1,hy.1])
  have h₂ : w ≤ 0 := min_le_right _ _
  have hl : 0 ≤ w+(x+y) := by linarith
  have hu : w+(x+y) ≤ z := by linarith [show w ≤ -1*y+(-1*x+z) from min_le_left ..]
  have hb : 0 ≤ w^2-w*(x+y)+(x+y)^2 := by nlinarith [sq_nonneg (w-(x+y))]
  have ht : w^2-w*(x+y)+(x+y)^2 ≤ 12 := by
    have hw : -2 ≤ w := by linarith [hx.2,hy.2]
    have hh : x+y ≤ 2 := by linarith [hx.2,hy.2]
    have hn : 0 ≤ x+y := by linarith [hx.1,hy.1]
    nlinarith only [h₂,hw,hh,hn,mul_le_mul (show -w ≤ 2 by linarith) hh hn (by norm_num)]
  change 0 ≤ w^3 + (x+y)^3 ∧ w^3 + (x+y)^3 ≤ _
  constructor
  · linarith only [mul_nonneg hl hb]
  · linarith only [mul_le_mul hu ht hb hz]

theorem neg_bounds (hq : 0 < q) (hu : q ≤ 1/4) :
    0 ≤ neg3 q (-1) (-1) (offset q)+(q/2+q^2) ∧
    neg3 q (-1) (-1) (offset q)+(q/2+q^2) ≤ 12*q^2 := by
  have ht : q ≤ 1 := by linarith
  have hb := (offset_spec hq (by linarith)).1.le
  rw [←sum_cube hq.le ht,neg3,
    ← mean_add _ (by unfold Function.uncurry;fun_prop) (by unfold Function.uncurry;fun_prop)]
  constructor
  · refine le_trans (mean_const hq.le ht 0).symm.le ?_
    exact mean_mono _ continuous_const (by unfold Function.uncurry;fun_prop)
      (fun _ hx _ hy => (cube_control hx hy hb).1)
  · refine le_trans ?_ (mean_const hq.le ht (12*q^2)).le
    exact mean_mono _ (by unfold Function.uncurry;fun_prop) continuous_const
      (fun _ hx _ hy => (cube_control hx hy hb).2.trans
        (mul_le_mul_of_nonneg_left (offset_bound hq hu) (by norm_num)))

theorem rare : ∀ᶠ q in small, 0 < q ∧ q ≤ 1/4096 := by
  filter_upwards [self_mem_nhdsWithin,tend_q.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/4096 by norm_num))] with q h h' using ⟨h,le_of_lt h'⟩

theorem neg_limit : Tendsto (fun q => neg3 q (-1) (-1) (offset q)/q) small (𝓝 (-1/2)) := by
  have he : Tendsto (fun q => neg3 q (-1) (-1) (offset q)/q+(1/2+q)) small (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun q => 12*q) small (𝓝 0) by
      simpa using tend_q.const_mul 12)
    · filter_upwards [rare] with q h
      apply le_of_mul_le_mul_right _ h.1
      rw [zero_mul, add_mul,div_mul_cancel₀ _ h.1.ne']
      linarith only [(neg_bounds h.1 (by linarith [h.2])).1]
    · filter_upwards [rare] with q h
      apply le_of_mul_le_mul_right _ h.1
      rw [add_mul,div_mul_cancel₀ _ h.1.ne']
      linarith only [(neg_bounds h.1 (by linarith [h.2])).2]
  have ht := he.sub ((tendsto_const_nhds (x:=(1:ℝ)/2)).add tend_q)
  simpa [neg_div] using ht

#print axioms neg_limit

end
end MAIS.O4.Endpoint
