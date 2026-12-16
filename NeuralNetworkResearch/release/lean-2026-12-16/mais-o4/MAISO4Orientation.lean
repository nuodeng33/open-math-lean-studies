import MAISO4Tilt
/-! # Excluding the opposite orientation by a single active event -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q z g t : ℝ}

theorem pos_floor (hq : 0 ≤ q) (hu : q ≤ 1) (g t b : ℝ) :
    (1-q)*q*H g b ≤ pos2 q g t b := by
  have hs := sub_nonneg.mpr hu
  have ht := sub_le_self (1:ℝ) hq
  have hc : Continuous (fun x => ∫ y, relu (g*y+(t*x+b))^2 ∂coordinateLaw (1-q)) := by
    apply contE
    unfold Function.uncurry relu
    fun_prop
  unfold pos2 mean H
  rw [split_law hs ht hc,mul_zero,zero_add,
    split_law hs ht (by unfold relu;fun_prop),show 1-(1-q)=q by ring,mul_assoc]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hs)
    (mul_nonneg hq (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _))

theorem two_sq (u v b : ℝ) (h : 0 ≤ u+v) :
    ((u+v)/2)^2 ≤ relu (u+b)^2 + relu (v+b)^2 + 2*b^2 := by
  have hh : (u+v)^2 ≤ (relu (u+b)+relu (v+b)-2*b)^2 := by
    refine pow_le_pow_left₀ h ?_ 2
    linarith only [show u+b ≤ relu (u+b) from le_max_right ..,
      show v+b ≤ relu (v+b) from le_max_right ..]
  linarith only [hh,sq_nonneg (relu (u+b)-relu (v+b)),
    sq_nonneg (relu (u+b)+relu (v+b)+2*b)]

theorem plus_floor (hz : 0 ≤ z) (he : g+t=2*z) (b : ℝ) :
    z^2/3 ≤ H g b + H t b + 2*b^2 := by
  letI := coordinateLaw_probability (s:=0) le_rfl zero_le_one
  have hi : (∫ y, z^2*y^2 ∂coordinateLaw 0) ≤
      ∫ y, relu (g*y+b)^2+relu (t*y+b)^2+2*b^2 ∂coordinateLaw 0 := by
    refine integral_mono_ae (coordinate_integrable _ (by fun_prop))
      (coordinate_integrable _ (by unfold relu;fun_prop)) ?_
    filter_upwards [coordinateLaw_ae_unit 0] with y hy
    have hxy : g*y+t*y=2*z*y := by rw [←add_mul,he]
    have ht := two_sq (g*y) (t*y) b ((mul_nonneg (by positivity : 0 ≤ 2*z) hy.1).trans_eq hxy.symm)
    rw [hxy] at ht
    linarith only [ht]
  rw [integral_const_mul,Upow,integral_add (coordinate_integrable _ (by unfold relu;fun_prop))
      (integrable_const _),integral_const,
    integral_add (coordinate_integrable _ (by unfold relu;fun_prop))
      (coordinate_integrable _ (by unfold relu;fun_prop))] at hi
  norm_num at hi
  unfold H
  linarith only [hi]

theorem orientation (hq : 0 < q) (hu : q ≤ 1/4096) (hz : 0 ≤ z) (he : g+t=2*z) (b : ℝ) :
    q/128 * z^2 ≤ (1-q)*pos2 q g t b+q/4*(b+q*z)^2 := by
  have h : q ≤ 1 := by linarith
  have hswap : pos2 q g t b = pos2 q t g b := by
    unfold pos2
    rw [mean_swap _ (by unfold Function.uncurry relu;fun_prop)]
    simp_rw [show ∀ y x, g*x+(t*y+b) = t*y+(g*x+b) from fun _ _ => by ring]
  have hp := pos_floor hq.le h g t b
  have ht := pos_floor hq.le h t g b
  rw [←hswap] at ht
  have hs : q/2 ≤ (1-q)*q := by nlinarith
  have hh : 0 ≤ pos2 q g t b := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hb := plus_floor hz he b
  have hb' : b^2 ≤ 2*(b+q*z)^2+z^2/1024 := by
    linarith only [sq_nonneg (b+2*q*z),mul_le_mul_of_nonneg_right
      (show q^2 ≤ 1/2048 by nlinarith) (sq_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_left hb hq.le,mul_le_mul_of_nonneg_left hb' hq.le,
    (mul_le_mul_of_nonneg_right hs (H_nonneg g b)).trans hp,
    (mul_le_mul_of_nonneg_right hs (H_nonneg t b)).trans ht,
    mul_le_mul_of_nonneg_right hu hh,hh,mul_nonneg hq.le (sq_nonneg (b+q*z)),
    mul_nonneg hq.le (sq_nonneg z)]

#print axioms orientation

end
end MAIS.O4.Endpoint
