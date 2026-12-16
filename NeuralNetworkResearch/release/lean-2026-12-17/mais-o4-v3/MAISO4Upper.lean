import MAISO4Path
/-! # Pointwise upper expansion and cubic coefficient on the optimizing path -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform
variable {q K r d : ℝ}

def upper (q K r d : ℝ) :=
  2*r*pad q K*(A q)^2 + 2*ripple q r 0 (A q*r) 0 (-d) +
    q*J (1+r*(d*height q))*neg3 q (-d) (-d) (d*offset q) +
      (alpha q-2*A q*slope q)*(d*height q)

set_option maxHeartbeats 700000 in
theorem upper_limit (h : Admissible q K) :
    Tendsto (fun r => upper q K r (turn q r)) small (𝓝 (beta q)) := by
  have hn : Continuous (fun d : ℝ => neg3 q (-d) (-d) (d*offset q)) := by fun_prop
  have hc : ContinuousAt (fun p : ℝ × ℝ => upper q K p.1 p.2) (0,rho q) := by
    unfold upper ripple diffBB cc dd J
    fun_prop (disch := simp [h.pos.ne'])
  have he : upper q K 0 (rho q) = beta q := by
    rw [←winner_third h.toRegular,upper,mul_zero (A q),ripple_zero,thirdTerm,J]
    simp only [zero_mul,add_zero,one_pow]
    linear_combination 4*slope q * (rho q * height q) * h.scale
  rw [←he]
  exact hc.tendsto.comp (tend_q.prodMk_nhds (turn_limit q))

theorem path_Q (hd : 0 < d) (hs : d^2 = (A q/2)*(1+r*d*height q)) :
    Q q (-d) (-d) (d*height q) (d*offset q) = alpha q*(1+r*d*height q) := by
  have hc := Q_scale hd.le q (-1) (-1) (height q) (offset q)
  rw [mul_neg_one,Q_winner,hs] at hc
  rw [hc,alpha]
  ring

theorem upper_bound (h : Admissible q K) (hr : 0 < r) (hd : 0 < d)
    (hs : d^2 = (A q/2)*(1+r*d*height q)) (hu : 0 ≤ 1+r*d*height q)
    (hr' : r/Real.sqrt 2 ≤ 1/2)
    (he : Smooth (A q+r*0) (-A q+r*(A q*r)) (B q+r*0) (r*(-d)))
    (hh : |r*(d*height q)|+|r*(d*offset q)|+|r*(-d)|+|r*(-d)| < 1) :
    P q (1-r^2) ≤ P q 1 + alpha q*r^2+r^3*upper q K r d := by
  refine (path_competitor h hr hd hs hu hr').trans ?_
  rw [pair_exact h.toRegular _ _ _ _ he,solo_exact h.toRegular hr.le _ _ _ _ hh,h.exact]
  simp only [mul_zero,add_zero] at he ⊢
  have hp := h.core_up he.1
  have ht := path_Q hd hs
  unfold upper baseQ
  unfold Q iso at ht
  linarith only [hp,congrArg (fun x => r^2*x) ht,congrArg (fun x => r^2*slope q*x) hs]

#print axioms upper_bound
#print axioms upper_limit

end
end MAIS.O4.Endpoint
