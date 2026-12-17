module

public import TaylorPolynomial
public import QuadrantDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! The bound on the physical residual is on its derivative, not a bound
on its value divided by the root factor. It is uniform in both coordinates,
including near the two axes. -/
open Filter Topology Asymptotics
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def removeThrough (p : FormalMultilinearSeries ℝ E ℝ) (m : ℕ) :
    FormalMultilinearSeries ℝ E ℝ := fun k => if m < k then p k else 0

theorem powerSeries_removeThrough {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    {r : ENNReal} (h : HasFPowerSeriesOnBall f p 0 r) (m : ℕ)
    (hv : ∀ k < m, ∀ y, p k (fun _ => y) = 0) :
    HasFPowerSeriesOnBall (fun y => f y - p m (fun _ => y)) (removeThrough p m) 0 r := by
  refine ⟨h.r_le.trans (FormalMultilinearSeries.radius_le_of_le ?_),h.r_pos,?_⟩
  · intro k
    by_cases hk : m < k <;> simp [removeThrough,hk]
  · intro y hy
    have hS := (h.hasSum hy).sub (hasSum_ite_eq m (p m (fun _ => y)))
    simp only [zero_add] at hS ⊢
    refine hS.congr_fun ?_
    intro k
    by_cases hk : m < k
    · have hn : k ≠ m := by omega
      simp [removeThrough,hk,hn]
    · by_cases he : k = m
      · subst k
        simp [removeThrough]
      · have hk' : k < m := by omega
        simp [removeThrough,hk,he,hv k hk' y]

theorem raw_remainder_derivative_bound {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    (h : HasFPowerSeriesAt f p 0) (m : ℕ) (hv : ∀ k < m, ∀ y, p k (fun _ => y) = 0) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 (0 : E),
      DifferentiableAt ℝ (fun x => f x - p m (fun _ => x)) y ∧
      ‖fderiv ℝ (fun x => f x - p m (fun _ => x)) y‖ ≤ C * ‖y‖^m := by
  obtain ⟨r,hr⟩ := h
  let q := removeThrough p m
  let F : E → ℝ := fun y => f y - p m (fun _ => y)
  have hF : HasFPowerSeriesOnBall F q 0 r := powerSeries_removeThrough hr m hv
  have hD := hF.fderiv
  have hS (y : E) : q.derivSeries.partialSum m y = 0 := by
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_eq_zero
    intro k hk
    have hn : ¬ m < k+1 := by
      have hh := Finset.mem_range.mp hk
      omega
    rw [q.derivSeries_eq_zero (by simp [q,removeThrough,hn]),ContinuousMultilinearMap.zero_apply]
  have H := hD.hasFPowerSeriesAt.isBigO_sub_partialSum_pow m
  simp only [zero_add,hS,sub_zero] at H
  obtain ⟨C,hC,hO⟩ := H.exists_nonneg
  refine ⟨C,hC,?_⟩
  filter_upwards [hO.bound, Metric.eball_mem_nhds (0 : E) hF.r_pos] with y hy hb
  have hb' : (‖y‖₊ : ENNReal) < r := by simpa only [Metric.mem_eball,edist_nndist,nndist_zero_right] using hb
  have hDiff := (hF.hasFDerivAt hb').differentiableAt
  exact ⟨by simpa only [zero_add] using hDiff,
    by simpa only [norm_pow,_root_.norm_norm] using hy⟩

theorem raw_second_coordinate_bound {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}
    (h : HasFPowerSeriesAt f p 0) (m : ℕ) (hv : ∀ k < m, ∀ y, p k (fun _ => y) = 0) :
    ∃ C ≥ 0, ∀ᶠ y : ℝ × ℝ in 𝓝 (0,0),
      DifferentiableAt ℝ (fun x => f (y.1,x) - p m (fun _ => (y.1,x))) y.2 ∧
      |deriv (fun x => f (y.1,x) - p m (fun _ => (y.1,x))) y.2| ≤ C * ‖y‖^m := by
  obtain ⟨C,hC,hD⟩ := raw_remainder_derivative_bound h m hv
  refine ⟨C,hC,?_⟩
  filter_upwards [hD] with y ⟨hF,hB⟩
  let F : ℝ × ℝ → ℝ := fun x => f x - p m (fun _ => x)
  let v : ℝ := y.2
  have he : HasFDerivAt (fun x : ℝ => (y.1,x))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) v :=
    (hasFDerivAt_const y.1 v).prodMk (hasFDerivAt_id v)
  have H := hF.hasFDerivAt.comp v he
  change HasFDerivAt (fun x => F (y.1,x))
    ((fderiv ℝ F y).comp ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) v at H
  refine ⟨H.differentiableAt,?_⟩
  rw [H.hasDerivAt.deriv]
  change |fderiv ℝ F y (0,1)| ≤ _
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ F y).le_opNorm (0,1)).trans (by simpa [Prod.norm_def] using hB)

theorem actual_residual_analytic {n : ℕ} (c : Fin (n+1) → ℝ)
    (g : ℝ × ℝ → Fin n → ℝ) (h0 : g (0,0) = 1) (hg : ContDiffAt ℝ ω g (0,0)) :
    AnalyticAt ℝ (reducedBorder c g) (0,0) := by
  apply ContDiffAt.analyticAt
  have H : ContDiffAt ℝ ω
      (fun z : BorderParams n => plusCoefficient (actualBorderMatrix c z) (n+1))
      (1,(0,0)) :=
    local_plusCoefficient (actualBorderMatrix c) _ (local_actualBorderMatrix c 1 0) (n+1)
  rw [← h0] at H
  have HC : ContDiffAt ℝ ω (fun x : ℝ × ℝ => (g x,x)) (0,0) := hg.prodMk contDiffAt_id
  exact ContDiffAt.comp (f := fun x : ℝ × ℝ => (g x,x)) (0,0) H HC

#print axioms IE28.raw_second_coordinate_bound
#print axioms IE28.actual_residual_analytic

end
end IE28
