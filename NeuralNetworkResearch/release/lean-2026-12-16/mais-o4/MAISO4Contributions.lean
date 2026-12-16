import MAISO4Cosine
/-! # Small-density limits of the three cubic contributions in angular units
We split off the variance before passing to the limit; a residual affine/hinge
term vanishes at scale q². -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def factor (q : ℝ) := (Real.sqrt 2/2)^3*rho q^3
def variance (q : ℝ) := factor q*(2*curvature q*sigma q*height q)
def centered (q : ℝ) := factor q*(-2*skew q*kappa q)
def clipping (q : ℝ) := factor q*(2*q/3*neg3 q (-1) (-1) (offset q))
def residual (q : ℝ) := factor q*((2*sigma q*q+tailLoss q)*height q)

theorem contributions (q : ℝ) : (Real.sqrt 2/2)^3*beta q =
    variance q+centered q+clipping q+residual q := by
  unfold variance centered clipping residual factor beta thirdTerm rate iso
  ring

theorem factor_limit : Tendsto factor small (𝓝 (1/8)) := by
  have he := (rho_limit.pow 3).const_mul ((Real.sqrt 2/2)^3)
  rw [←mul_pow,show Real.sqrt 2/2*(Real.sqrt 2/2)=1/2 by
    rw [←sq,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num] at he
  norm_num at he
  exact he

theorem variance_limit : Tendsto (fun q => variance q/q^2) small (𝓝 (1/8)) := by
  have he := factor_limit.mul ((((curvature_limit.const_mul 2).mul sigma_rate).mul height_rate))
  norm_num at he
  refine he.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold variance
  field_simp

theorem centered_limit : Tendsto (fun q => centered q/q^2) small (𝓝 (-(1/48))) := by
  have he := factor_limit.mul ((skew_limit.const_mul (-2)).mul kappa_rate)
  norm_num at he
  refine he.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold centered
  field_simp

theorem clipping_limit : Tendsto (fun q => clipping q/q^2) small (𝓝 (-(1/24))) := by
  have he := factor_limit.mul (neg_limit.const_mul (2/3))
  norm_num at he
  refine he.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold clipping
  field_simp

theorem residual_limit : Tendsto (fun q => residual q/q^2) small (𝓝 0) := by
  have he := factor_limit.mul (((((sigma_rate.mul tend_q).const_mul 2).add tail_rate).mul height_rate))
  norm_num at he
  refine he.congr' ?_
  filter_upwards [rare] with q h
  have hp := h.1
  unfold residual
  field_simp
  

#print axioms contributions
#print axioms variance_limit
#print axioms centered_limit
#print axioms clipping_limit
#print axioms residual_limit

end
end MAIS.O4.Endpoint
