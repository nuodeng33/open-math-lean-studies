module

public import MAISO2Smooth

@[expose] public section

/-! Stability of the expectation and its jet under vanishing
perturbations of the implemented count coefficients. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {f g h : ℝ → ℝ} {u w : Batch → ℝ → ℝ}
variable {A C : Batch → ℝ}

theorem approxOn.perturb (hu : approxOn u f) (hw : approxOn w g) (hg : Continuous g)
    (hA : Tendsto A bulk (𝓝 0)) : approxOn (fun v z => u v z + A v*w v z) f := by
  obtain ⟨M,hM⟩ := isCompact_Icc (a:=(-1:ℝ)) (b:=1) |>.exists_bound_of_continuousOn hg.continuousOn
  simp only [Real.norm_eq_abs] at hM
  have hh : Tendsto (fun v => |A v| *(M+1)) bulk (𝓝 0) := by
    simpa using hA.abs.mul_const (M+1)
  intro ε he
  filter_upwards [hu (ε/2) (half_pos he),hw 1 zero_lt_one,hh.eventually (gt_mem_nhds (half_pos he))]
    with v ha hb hc z hz
  have hm : |w v z| ≤ M+1 := by
    linarith only [abs_sub_abs_le_abs_sub (w v z) (g z),hM z (abs_le.mp hz),hb z hz]
  rw [add_sub_right_comm]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul]
  linarith only [ha z hz,show |A v| *(M+1) < ε/2 from hc,
    mul_le_mul_of_nonneg_left hm (abs_nonneg (A v))]

def corrected (f g h : ℝ → ℝ) (A C : Batch → ℝ) (v : Batch) (z : ℝ) :=
  f z + A v*g z + C v*h z

theorem correct_mean (f g h : ℝ → ℝ) (A C : Batch → ℝ) (v : Batch) (z : ℝ) :
    runMean v (corrected f g h A C v) z =
    runMean v f z + A v*runMean v g z + C v*runMean v h z := by
  unfold runMean samples corrected
  simp only [avg_add,avg_mul]

theorem correct_slope (f g h : ℝ → ℝ) (A C : Batch → ℝ) (v : Batch) (z : ℝ) :
    runSlope v (corrected f g h A C v) z =
    runSlope v f z + A v*runSlope v g z + C v*runSlope v h z := by
  apply (run_deriv v _ z).unique
  rw [show runMean v (corrected f g h A C v) =
    fun z => runMean v f z + A v*runMean v g z + C v*runMean v h z from
      funext (correct_mean f g h A C v)]
  exact ((run_deriv v f z).add ((run_deriv v g z).const_mul _)).add
    ((run_deriv v h z).const_mul _)

theorem correct_curv (f g h : ℝ → ℝ) (A C : Batch → ℝ) (v : Batch) (z : ℝ) :
    runCurv v (corrected f g h A C v) z =
    runCurv v f z + A v*runCurv v g z + C v*runCurv v h z := by
  apply (slope_deriv v _ z).unique
  rw [show runSlope v (corrected f g h A C v) =
    fun z => runSlope v f z + A v*runSlope v g z + C v*runSlope v h z from
      funext (correct_slope f g h A C v)]
  exact ((slope_deriv v f z).add ((slope_deriv v g z).const_mul _)).add
    ((slope_deriv v h z).const_mul _)

#print axioms correct_curv
#print axioms approxOn.perturb

theorem SmoothTest.shrink (hf : SmoothTest f) (hA : Tendsto A bulk (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ v in bulk, ∀ x, |A v*f x| ≤ ε := by
  obtain ⟨M,hM⟩ := hf.comp.exists_bound_of_continuous hf.diff.continuous
  have hx : Tendsto (fun v => |A v| *M) bulk (𝓝 0) := by simpa using hA.abs.mul_const M
  filter_upwards [hx.eventually (gt_mem_nhds he)] with v hv x
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM x)
    (abs_nonneg _)).trans (show |A v| *M < ε from hv).le

theorem corrected_approx (hf : SmoothTest f) (hg : SmoothTest g) (hh : SmoothTest h)
    (hA : Tendsto A bulk (𝓝 0)) (hC : Tendsto C bulk (𝓝 0)) :
    approxOn (fun v => runCurv v (corrected f g h A C v)) (deriv (deriv f)) := by
  have he := (hf.curvs.perturb hg.curvs hg.last hA).perturb hh.curvs hh.last hC
  intro ε hε
  filter_upwards [he ε hε] with v hv z hz
  rw [correct_curv]
  exact hv z hz

#print axioms corrected_approx

end
end MAIS.O2.Scalar
