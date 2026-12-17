module

public import MAISO2Forward

@[expose] public section

/-! Uniform C² passage for effective, not raw, sample size. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {f g : ℝ → ℝ} {u : Batch → ℝ → ℝ}

structure SmoothTest (f : ℝ → ℝ) : Prop where
  diff : ContDiff ℝ 2 f
  comp : HasCompactSupport f

def approxOn (u : Batch → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v in bulk, ∀ z, |z| ≤ 1 → |u v z - f z| ≤ ε

theorem approxOn.atPoint (h : approxOn u f) (hx : |x| ≤ 1) :
    Tendsto (fun v => u v x) bulk (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [h (ε/2) (half_pos he)] with v hv
  rw [Real.dist_eq]
  exact (hv x hx).trans_lt (half_lt_self he)

theorem SmoothTest.first (h : SmoothTest f) : Differentiable ℝ f :=
  h.diff.differentiable (by norm_num)

theorem SmoothTest.second (h : SmoothTest f) : Differentiable ℝ (deriv f) :=
  h.diff.differentiable_deriv_two

theorem SmoothTest.last (h : SmoothTest f) : Continuous (deriv (deriv f)) := by
  have h1 : ContDiff ℝ 1 (deriv f) := h.diff.deriv'
  have h2 : ContDiff ℝ 0 (deriv (deriv f)) := h1.deriv'
  exact h2.continuous

theorem SmoothTest.values (h : SmoothTest f) : approxOn (fun v => runMean v f) f := by
  intro ε he
  filter_upwards [uniform_avg h.diff.continuous h.comp he] with v hv z hz
  exact hv z hz _ _ (samples_stencil v f)

theorem SmoothTest.slants (h : SmoothTest f) : approxOn (fun v => runSlope v f) (deriv f) := by
  intro ε he
  filter_upwards [uniform_avg h.second.continuous h.comp.deriv he] with v hv z hz
  exact hv z hz _ _ (slopes_stencil v h.first)

theorem SmoothTest.curvs (h : SmoothTest f) :
    approxOn (fun v => runCurv v f) (deriv (deriv f)) := by
  obtain ⟨M,hM⟩ := h.comp.deriv.deriv.exists_bound_of_continuous h.last
  simp only [Real.norm_eq_abs] at hM
  intro ε he
  filter_upwards [uniform_avg h.last h.comp.deriv.deriv (half_pos he),high (2*M/ε)] with v hv hN z hz
  have h2 := hv z hz _ _ (curv_stencil v h.first h.second)
  let a := avgCount (coinAt v.b z) v.n (curv v f)
  let t := deriv (deriv f) z
  have h3 : |a-t| ≤ ε/2 := h2
  have h4 : v.eff ≤ v.size := mul_le_of_le_one_right (v.positive.le)
    (by nlinarith [v.hb.2,v.hb.1])
  have h5 : (1:ℝ) ≤ v.size := by exact_mod_cast (show 1 ≤ v.size by unfold Batch.size;omega)
  have h6 : t ≤ M := (le_abs_self _).trans (hM z)
  have h7 : -t ≤ M := (neg_le_abs _).trans (hM z)
  change |(1-1/(v.size:ℝ))*a-t| ≤ ε
  rw [abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp h3
  have ht := (div_le_iff₀ he).mp (hN.trans h4)
  have hn := v.positive
  constructor <;> field_simp <;>
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h5),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h5),ht,h6,h7,he]

#print axioms SmoothTest.values
#print axioms SmoothTest.slants
#print axioms SmoothTest.curvs

end
end MAIS.O2.Scalar
