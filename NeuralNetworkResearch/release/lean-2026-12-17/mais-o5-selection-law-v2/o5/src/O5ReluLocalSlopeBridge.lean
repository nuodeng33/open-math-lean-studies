import Batteries.Tactic.OpenPrivate
import O5AnalyticParameterLimit
import MAISSelectionCriticalLimit
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Apply the same local analytic slope/trapping mechanism to the original
nonsmooth ReLU Clarke trajectory, with no agnostic trajectory surrogate
and no assumption that the gate mask eventually becomes fixed. -/
open Filter Set MeasureTheory InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionEnergy MAIS.SelectionFaceOperator
open MAIS.SelectionCriticalLimit MAIS.O5ExponentialAngular MAIS.O5AnalyticTrap
open private MAIS.O5ExponentialAngular.antitone_tail_limit from O5ExponentialRayleighLimit

namespace MAIS.O5Regular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

/-- Explicit missing local inequality in the original piecewise-analytic
energy. Only the tangent physical Clarke velocities are tested. -/
def ReluPhysicalLocalSlope (rate : ℝ) : Prop :=
  ∀ q : Params I G, 0 ∈ clarke rate q →
    ∃ (R : ℝ), 0 < R ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∃ (C : ℝ), 0 < C ∧
      ∀ y w : Params I G, dist (parameterUnpack y) (parameterUnpack q) ≤ R →
        Tangent y w → -euclideanCovector w ∈ clarke rate y →
        |objective rate y-objective rate q|^α ≤ C*Real.sqrt (normSq w)

private theorem linear_interval_motion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {v : ℝ → E} {a b : ℝ} {p₀ p₁ : E}
    (hab : a ≤ b) (hV : IntervalIntegrable v volume a b)
    (hFTC : (∫ t in a..b, v t) = p₁-p₀) :
    IntervalIntegrable (L ∘ v) volume a b ∧
      (∫ t in a..b, L (v t)) = L p₁-L p₀ := by
  have hX : IntegrableOn v (Ioc a b) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hV
  have hY : IntegrableOn (L ∘ v) (Ioc a b) volume := L.integrable_comp hX
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hY,?_⟩
  calc
    _ = L (∫ t in a..b, v t) := L.intervalIntegral_comp_comm hV
    _ = _ := by rw [hFTC,map_sub]

private theorem relu_velocity_intervalIntegrable (rate T : ℝ)
    (p v : ℝ → Params I G) (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a)
    (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
    IntervalIntegrable v volume a b := by
  have hEnergy := (integral_energy_of_integral_velocity rate T p v hp hvel hcl ha hab
    (fun x y hx _ hxy => hFTC x y (ha.trans hx.1) hxy)).1
  have hEnergy' := (intervalIntegrable_const (c := (1:ℝ))).add hEnergy
  have hAux := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hEnergy'
  have hÆ : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv p t = v t := by
    filter_upwards [ae_restrict_of_ae hvel,ae_restrict_mem measurableSet_Ioc] with t ht hmem
    exact (ht (ha.trans_lt hmem.1)).deriv
  have hM : AEStronglyMeasurable v (volume.restrict (Ioc a b)) :=
    (stronglyMeasurable_deriv p).aestronglyMeasurable.congr hÆ
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hAux.mono' hM ?_)
  have hAtom (r : ℝ) : r ≤ 1+r^2 := by nlinarith only [sq_nonneg (r-1/2)]
  exact .of_forall (fun t => (hAtom ‖v t‖).trans (add_le_add_right (norm_sq_le_normSq (v t)) _))

private theorem relu_packed_intervalIntegrable_and_ftc (rate T : ℝ)
    (p v : ℝ → Params I G) (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a)
    (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (parameterUnpack ∘ v) volume a b ∧
      (∫ t in a..b, parameterUnpack (v t)) = parameterUnpack (p b)-parameterUnpack (p a) := by
  exact linear_interval_motion (parameterUnpack (I := I) (G := G)) hab
    (relu_velocity_intervalIntegrable rate T p v hp hvel hcl hFTC a b ha hab) (hFTC a b ha hab)

set_option maxHeartbeats 350000 in
theorem relu_parameter_limit_of_physical_local_slope (rate T : ℝ)
    (hRate : 0 < rate) (hSlope : ReluPhysicalLocalSlope (I := I) (G := G) rate)
    (p v : ℝ → Params I G) (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ q : Params I G, Tendsto p atTop (𝓝 q) := by
  let E t := objective rate (p t)
  let u := parameterUnpack ∘ p
  let w := parameterUnpack ∘ v
  obtain ⟨q,ts,htop,hpq,hcrit⟩ :=
    exists_critical_cluster_of_integral_velocity rate T p v hp hvel hcl hFTC hRate
  let z := parameterUnpack q
  obtain ⟨R,hR,α,hα,hα',C,hC,hLS⟩ := hSlope q hcrit
  have hMono : AntitoneOn E (Ici T) :=
    objective_antitone_of_integral_velocity rate T p v hp hvel hcl hFTC
  have hEb : ∀ t ≥ T, 0 ≤ E t := fun t _ => MAIS.SelectionCriticalLimit.objective_nonneg hRate.le _
  obtain ⟨l,hl⟩ := MAIS.O5ExponentialAngular.antitone_tail_limit E T hMono ⟨0,hEb⟩
  have hlq : l = objective rate q :=
    tendsto_nhds_unique (hl.comp htop) (((continuous_objective rate).tendsto q).comp hpq)
  let H t := E t-objective rate q
  have hLim : Tendsto H atTop (𝓝 0) := by simpa [H,hlq] using hl.sub_const (objective rate q)
  have hH (t : ℝ) (ht : T ≤ t) : 0 ≤ H t := by
    apply sub_nonneg.mpr
    rw [← hlq]
    exact le_of_tendsto hl ((eventually_ge_atTop t).mono (fun b hb => hMono ht (ht.trans hb) hb))
  have hMonoH : AntitoneOn H (Ici T) := fun a ha b hb hab =>
    sub_le_sub_right (hMono ha hb hab) _
  have hHu : ContinuousOn u (Ici T) := parameterUnpack.continuous.comp_continuousOn hp
  have hHD : ∀ᵐ t : ℝ, T < t → HasDerivAt H (-(‖w t‖)^2) t := by
    filter_upwards [ae_hasDerivAt_energy_on_tail rate T p v hp hvel hcl] with t ht hTt
    change HasDerivAt H (-(‖parameterUnpack (v t)‖)^2) t
    rw [show -(‖parameterUnpack (v t)‖)^2 = -normSq (v t) by rw [packed_sq_norm] ]
    exact (ht hTt).sub_const _
  have hLip (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      ∃ K : ℝ≥0, LipschitzOnWith K H (Icc a b) := by
    obtain ⟨K,hK⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hcl ha hab
      (fun x y hx _ hxy => hFTC x y (ha.trans hx.1) hxy)
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
    have hRange : MapsTo p (Icc a b) (Metric.closedBall 0 M) := fun t ht =>
      by simpa only [Metric.mem_closedBall,dist_zero_right] using hM t ht
    obtain ⟨L,hL⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) rate M
    have hLe := hL.comp hK hRange
    refine ⟨L*K,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    simpa only [H,E,Function.comp_def,Real.dist_eq,sub_sub_sub_cancel_right] using hLe.dist_le_mul x hx y hy
  have hVisit (r : ℝ) (hr : 0 < r) : ∃ᶠ t in atTop, dist (u t) z < r := by
    have hP : Tendsto (u ∘ ts) atTop (𝓝 z) := (parameterUnpack.continuous.tendsto q).comp hpq
    by_contra hc
    have hFar : ∀ᶠ t in atTop, ¬ dist (u t) z < r := not_frequently.mp hc
    obtain ⟨n,hn,hn'⟩ := ((Metric.tendsto_nhds.mp hP r hr).and (htop.eventually hFar)).exists
    exact hn' hn
  have hLoc : ∀ᵐ t : ℝ, T < t → dist (u t) z ≤ R → (H t)^α ≤ C*‖w t‖ := by
    filter_upwards [hvel,hcl,ae_tangent_of_hasDerivAt p v] with t ht hh htan hTt hClose
    have h := hLS (p t) (v t) hClose (htan (ht hTt)) (hh hTt)
    change |H t|^α ≤ C*Real.sqrt (normSq (v t)) at h
    rw [abs_of_nonneg (hH t hTt.le),←packed_sq_norm,Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have hIntW (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) : IntervalIntegrable w volume a b :=
    (relu_packed_intervalIntegrable_and_ftc rate T p v hp hvel hcl hFTC a b ha hab).1
  have hFTCW (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      (∫ t in a..b, w t) = u b-u a :=
    (relu_packed_intervalIntegrable_and_ftc rate T p v hp hvel hcl hFTC a b ha hab).2
  obtain ⟨q₀,hq₀⟩ := parameter_convergence_from_local_slope (u := u) (v := w) (H := H) (T := T) (α := α) (R := R) (C := C) (z := z) hR hα hα' hC hHu hMonoH
    hH hLim hVisit hLip hHD hLoc hIntW hFTCW
  have h := parameterEquiv.continuous.continuousAt.tendsto.comp hq₀
  exact ⟨parameterEquiv q₀,h.congr' (.of_forall fun t =>
    ContinuousLinearEquiv.apply_symm_apply parameterEquiv (p t))⟩

#print axioms relu_parameter_limit_of_physical_local_slope
end
end MAIS.O5Regular
