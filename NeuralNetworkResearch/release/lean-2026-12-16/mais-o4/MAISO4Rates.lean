import MAISO4MomentsLimit
import MAISO4Quadratic

/-! # The two coefficient limits in the original cap coordinate
First q is held fixed. The actual optimization passage, not just evaluation
at the quadratic optimizer, is a separate step. -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def thirdTerm (q g t u b : ℝ) :=
  -slope q*u*(g+t)^2+skew q*kappa q*(g^3+t^3)+(2*q/3)*neg3 q g t b
def rho (q : ℝ) := Real.sqrt (A q/2)
def alpha (q : ℝ) := rate q*(A q/2)
def beta (q : ℝ) := rho q ^ 3 * (thirdTerm q (-1) (-1) (height q) (offset q)+rate q*height q)

theorem offset_rate : Tendsto (fun q => offset q/q) small (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tend_q
  · filter_upwards [rare] with q h
    exact div_nonneg (offset_spec h.1 (by linarith [h.2])).1.le h.1.le
  · filter_upwards [rare] with q h
    rw [div_le_iff₀ h.1,←sq]
    exact offset_bound h.1 (by linarith [h.2])

theorem height_rate : Tendsto (fun q => height q/q) small (𝓝 (3/2)) := by
  have ht := (((tendsto_const_nhds (x:=(1:ℝ))).sub offset_rate).const_mul 3).div_const 2
  rw [sub_zero,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [rare] with q h
  unfold height
  have hp := h.1
  field_simp

theorem height_limit : Tendsto height small (𝓝 0) := by
  have ht := height_rate.mul tend_q
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [rare] with q h using div_mul_cancel₀ _ h.1.ne'

theorem sigma_rate : Tendsto (fun q => sigma q / q) small (𝓝 (1/3)) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ)/3)).sub (tend_q.div_const 4)
  rw [zero_div,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold sigma
  field_simp

theorem kappa_rate : Tendsto (fun q => kappa q / q) small (𝓝 (1/4)) := by
  have ht := ((tendsto_const_nhds (x:=(1:ℝ)/4)).sub (tend_q.div_const 2)).add
    ((tend_q.pow 2).div_const 4)
  norm_num only [zero_div,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold kappa
  field_simp

theorem iso_rate : Tendsto (fun q => iso q/q) small (𝓝 (1/3)) := by
  have ht := sigma_rate.mul (curvature_limit.add tend_q)
  rw [add_zero,mul_one] at ht
  refine ht.congr' (Eventually.of_forall fun q => ?_)
  unfold iso
  ring

theorem tail_rate : Tendsto (fun q => tailLoss q/q) small (𝓝 0) := by
  have hh : Tendsto (fun q => q^2/4) small (𝓝 0) := by simpa using (tend_q.pow 2).div_const 4
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [rare] with q h
    have hp : 0 ≤ pos2 q (-1) (-1) (offset q) :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hq := h.1
    have hs : 0 ≤ 1-q := by linarith [h.2]
    unfold tailLoss
    positivity
  · filter_upwards [rare] with q h
    rw [div_le_iff₀ h.1]
    linarith only [tail_upper h.1 (by linarith [h.2])]

theorem rate_limit : Tendsto (fun q => rate q/q) small (𝓝 (2/3)) := by
  have ht := (((slope_limit.mul tend_q).const_mul 4).add (iso_rate.const_mul 2)).add tail_rate
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold rate
  field_simp

theorem alpha_limit : Tendsto (fun q => alpha q/q) small (𝓝 (1/3)) := by
  have ht := rate_limit.mul (A_limit.div_const 2)
  norm_num at ht
  refine ht.congr' (Eventually.of_forall fun q => ?_)
  unfold alpha
  ring

theorem rho_limit : Tendsto rho small (𝓝 (Real.sqrt 2/2)) := by
  have he : Real.sqrt ((1:ℝ)/2)=Real.sqrt 2/2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2/2), div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [←he]
  exact (A_limit.div_const 2).sqrt

theorem beta_limit : Tendsto (fun q => beta q/q^2) small (𝓝 (Real.sqrt 2/8)) := by
  have ht := (rho_limit.pow 3).mul (((((slope_limit.mul height_limit).const_mul (-4)).add
    ((skew_limit.mul kappa_rate).const_mul (-2))).add (neg_limit.const_mul (2/3))).add
    (rate_limit.mul height_rate))
  have he : (Real.sqrt 2/2)^3*
      (-4*((-1/6)*0) + -2*(1/3*(1/4)) + (2/3)*(-1/2) + 2/3*(3/2)) =
        Real.sqrt 2/8 := by
    rw [div_pow,pow_succ (Real.sqrt 2) 2,Real.sq_sqrt (by norm_num)]
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold beta thirdTerm
  field_simp
  ring

#print axioms alpha_limit
#print axioms beta_limit

end
end MAIS.O4.Endpoint
