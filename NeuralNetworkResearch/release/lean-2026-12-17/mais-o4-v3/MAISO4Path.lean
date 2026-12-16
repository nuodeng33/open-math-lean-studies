import MAISO4Admissible
/-! # Exact feasible path realizing the quadratic winner to first order -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K r d : ℝ}
def turn (q r : ℝ) :=
  let x := r*rho q*height q/2
  rho q*(Real.sqrt (1+x^2)+x)

theorem turn_limit (q : ℝ) : Tendsto (turn q) small (𝓝 (rho q)) := by
  have hc : Continuous (turn q) := by unfold turn;fun_prop
  simpa [turn] using (hc.tendsto 0).comp tend_q

theorem turn_sq (h : Admissible q K) (r : ℝ) :
    turn q r ^ 2 = (A q/2)*(1+r*turn q r*height q) := by
  rw [←h.scale]
  unfold turn
  generalize hx : r*rho q*height q/2 = x
  have hs := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
  dsimp only
  rw [show r*(rho q*(Real.sqrt (1+x^2)+x))*height q = 2*x*(Real.sqrt (1+x^2)+x)
    by rw [←hx];ring]
  linear_combination rho q^2 * hs

theorem ratio_sq (r : ℝ) : 2*(r/Real.sqrt 2)^2 = r^2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem nose_turn (h : Admissible q K) (hr : 0 < r) (hd : 0 < d)
    (hs : d^2 = (A q/2)*(1+r*d*height q)) (hu : 0 ≤ 1+r*d*height q) :
    nose (A q) (1+r*d*height q) (r/Real.sqrt 2) = r*(-d) := by
  unfold nose
  have hz : -(Real.sqrt (A q)*(r/Real.sqrt 2)*Real.sqrt (1+r*d*height q)) = r*(-d) := by
    rw [mul_neg]
    congr 1
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt h.pos.le,Real.sq_sqrt hu,mul_pow,hs]
    linear_combination A q*(1+r*d*height q)/2*ratio_sq r
  simpa only [neg_mul] using hz

theorem path_competitor (h : Admissible q K) (hr : 0 < r) (hd : 0 < d)
    (hs : d^2 = (A q/2)*(1+r*d*height q)) (hu : 0 ≤ 1+r*d*height q)
    (hr' : r/Real.sqrt 2 ≤ 1/2) :
    P q (1-r^2) ≤ 2*pairScaled q r 0 (A q*r) 0 (-d)+
      soloScaled q r (-d) (-d) (d*height q) (d*offset q) := by
  have hc := competitor h.hq.le (by linarith [h.hu]) h.pos.le hu
    (by positivity) hr' (B q-r*(-d)*(q/2)) (r*(d*offset q))
  rw [ratio_sq,nose_turn h hr hd hs hu,show -A q*(1-r^2) = -A q+r*(A q*r) by ring] at hc
  simpa only [pairScaled,soloScaled,mul_zero,add_zero,←mul_assoc r d (height q)] using hc

#print axioms path_competitor

end
end MAIS.O4.Endpoint
