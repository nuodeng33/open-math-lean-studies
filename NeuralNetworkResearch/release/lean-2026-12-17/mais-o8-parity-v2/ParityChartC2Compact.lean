import ParityChartC2Smooth

/-! # Uniform small positive radius controls on any compact terminal/transverse box. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem uniform_compact_parameter {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace Z] {x₀ : X} {K : Set Y} (hK : IsCompact K) {f : X × Y → Z}
    (hf : ∀ y ∈ K, ContinuousAt f (x₀,y)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, dist (f (x,y)) (f (x₀,y)) < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have hP : ContinuousAt (fun z : X × Y => (x₀,z.2)) (x₀,y) :=
    continuousAt_const.prodMk continuousAt_snd
  have hr : ContinuousAt (fun z : X × Y => f (x₀,z.2)) (x₀,y) :=
    ContinuousAt.comp' (f := fun z : X × Y => (x₀,z.2)) (hf y hy) hP
  have hu := (hf y hy).dist hr
  have ht := hu.eventually_lt (g := fun _ : X × Y => ε) tendsto_const_nhds
    (show dist (f (x₀,y)) (f (x₀,y)) < ε by simpa using he)
  exact ht

theorem pair_uniform_at_zero {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {K : Set (ℝ × Plane)} (hK : IsCompact K)
    (h₁ : ∀ y ∈ K, rate η b m 1 (0,y) ≠ 0)
    (h₂ : ∀ y ∈ K, rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (0,y)) ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K,
      dist (pairPlane η b m (r,y)) (pairPlane η b m (0,y)) < ε ∧
      ‖fderiv ℝ (pairPlane η b m) (r,y)-fderiv ℝ (pairPlane η b m) (0,y)‖ < ε := by
  have hh (y : ℝ × Plane) (hy : y ∈ K) :=
    pairPlane_analytic (h₁ y hy) (h₂ y hy)
  have hc (y : ℝ × Plane) (hy : y ∈ K) :
      ContinuousAt (fderiv ℝ (pairPlane η b m)) (0,y) := by
    have hD : ContDiffAt ℝ 1 (pairPlane η b m) (0,y) := (hh y hy).contDiffAt
    exact (hD.fderiv_right (m:=0) (by norm_num)).continuousAt
  filter_upwards [uniform_compact_parameter hK (fun y hy => (hh y hy).continuousAt) he,
    uniform_compact_parameter hK hc he] with r hf hd y hy
  exact ⟨hf y hy,by simpa only [dist_eq_norm] using hd y hy⟩

theorem pair_radius_drift {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {K : Set (ℝ × Plane)} (hK : IsCompact K) {cap : ℝ}
    (h₁ : ∀ y ∈ K, 0 < rate η b m 1 (0,y))
    (h₂ : ∀ y ∈ K, 0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (0,y)))
    (hc : ∀ y ∈ K, pairRate η b m (0,y) < cap) :
    ∃ A ≥ 0, ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K,
      0 < rate η b m 1 (r,y) ∧
      0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (r,y)) ∧
      pairRate η b m (r,y) < cap ∧
      |(orthoPair η b m (r,y)).2.1-y.1| ≤ A*r^2 := by
  have he (y : ℝ × Plane) (hy : y ∈ K) :
      ContinuousAt (pairLongError η b m) (0,y) :=
    (pairLongError_analytic (h₁ y hy).ne').continuousAt
  have hEc : ContinuousOn (fun y : ℝ × Plane => |pairLongError η b m (0,y)|) K := by
    intro y hy
    have hP : ContinuousAt (fun t : ℝ × Plane => ((0:ℝ),t)) y :=
      continuousAt_const.prodMk continuousAt_id
    exact (((he y hy).comp hP).abs).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hEc).bddAbove
  refine ⟨max C 0+1,by positivity,?_⟩
  have hq : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K,
      0 < rate η b m 1 (r,y) ∧
      0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (r,y)) ∧
      pairRate η b m (r,y) < cap := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have hA := (chartRate_analytic η b m 1 (0,y)).continuousAt
    have hB : ContinuousAt (fun z : Box =>
        rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z)) (0,y) :=
      ((chartRate_analytic η b Length827Bridge.full (-1) _).continuousAt).comp
         (orthoStep_analytic η b m 1 (h₁ y hy).ne').continuousAt
    have hC := (pairRate_analytic (h₁ y hy).ne').continuousAt
    exact (tendsto_const_nhds.eventually_lt hA.tendsto (h₁ y hy)).and
      ((tendsto_const_nhds.eventually_lt hB.tendsto (h₂ y hy)).and
        (hC.tendsto.eventually_lt tendsto_const_nhds (hc y hy)))
  filter_upwards [hq,uniform_compact_parameter hK he (by norm_num : (0:ℝ)<1)] with r hq hd y hy
  obtain ⟨h₁',h₂',h₃'⟩ := hq y hy
  refine ⟨h₁',h₂',h₃',?_⟩
  have hB : |pairLongError η b m (0,y)| ≤ C := hC ⟨y,hy,rfl⟩
  have hD : |pairLongError η b m (r,y)-pairLongError η b m (0,y)| < 1 := by
    simpa only [Real.dist_eq] using hd y hy
  have hh := abs_add_le (pairLongError η b m (r,y)-pairLongError η b m (0,y))
    (pairLongError η b m (0,y))
  have hT : |pairLongError η b m (r,y)| ≤ max C 0+1 := by
    rw [sub_add_cancel] at hh
    linarith [le_max_left C (0:ℝ)]
  rw [pair_normal_form]
  dsimp only
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm (r^2)]
  exact mul_le_mul_of_nonneg_right hT (sq_nonneg r)

#print axioms pair_uniform_at_zero
#print axioms pair_radius_drift


end MAIS.CoinLine.ParityChart
