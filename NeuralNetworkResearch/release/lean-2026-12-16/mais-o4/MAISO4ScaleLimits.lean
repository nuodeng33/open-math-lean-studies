import MAISO4Gradient
/-! # High-sparsity limits of the three pair-row coefficients -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def curvature (q : ℝ) := bb q (A q) (-A q) (B q)
def skew (q : ℝ) := cc q (A q) (-A q) (B q)

private theorem compose {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0,1,0,0)) :
    Tendsto (fun q => f q (A q) (B q) (B q/q)) small (𝓝 (f 0 1 0 0)) :=
  hf.tendsto.comp (tend_q.prodMk_nhds (A_limit.prodMk_nhds (B_limit.prodMk_nhds B_rate)))

theorem slope_limit : Tendsto (fun q => slope q/q^2) small (𝓝 (-1/6)) := by
  let f (q a b z : ℝ) := ((1-q)*z*b^2)/(3*a^2)+vg a (-a) b
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0,1,0,0) := by unfold f vg J; fun_prop (disch := norm_num)
  have ht := compose (f:=f) hc
  rw [show f 0 1 0 0 = -1/6 by norm_num [f,vg,J]] at ht
  refine ht.congr' ?_
  filter_upwards [branch] with q h
  have hq := h.1
  have ha := h.2.2.1
  unfold slope dg f
  field_simp

theorem curvature_limit : Tendsto curvature small (𝓝 1) := by
  let f (q a b _z : ℝ) := bb q a (-a) b
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0,1,0,0) := by unfold f bb J; fun_prop (disch := norm_num)
  have ht := compose (f:=f) hc
  rw [show f 0 1 0 0 = 1 by norm_num [f,bb,J]] at ht
  exact ht

theorem skew_limit : Tendsto (fun q => skew q/q) small (𝓝 (1/3)) := by
  let f (q a b _z : ℝ) := (1-q)/(3*a)+q*J a*(b-a)/(-a)
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0,1,0,0) := by unfold f J; fun_prop (disch := norm_num)
  have ht := compose (f:=f) hc
  rw [show f 0 1 0 0 = 1/3 by norm_num [f,J]] at ht
  refine ht.congr' ?_
  filter_upwards [branch] with q h
  have hq := h.1
  have ha := h.2.2.1
  unfold skew cc f
  field_simp
  ring

#print axioms slope_limit
#print axioms curvature_limit
#print axioms skew_limit

end
end MAIS.O4.Endpoint
