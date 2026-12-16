import Batteries.Tactic.OpenPrivate
import O5AnalyticParameterLimit
import O5QuadraticLarge
import O5QuadraticACLaw
import O5ReluAnalyticFace

/-! The actual original quadratic path and selection law reduce to a
local analytic slope inequality at genuine square-model critical
points, uniformly for every positive decay rate. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionFaceOperator
open MAIS.O5ExponentialAngular MAIS.O5AnalyticTrap
open private MAIS.O5ExponentialAngular.antitone_tail_limit from O5ExponentialRayleighLimit

namespace MAIS.O5Regular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]
  [DecidableEq G] [DecidableEq I]

/-- The unproved analytic input only, in the original energy and true
Euclidean speed. This predicate has no built-in convergence assertion. -/
def QuadraticPhysicalLocalSlope (rate : ℝ) : Prop :=
  ∀ q : Params I G, QuadraticCritical rate q →
    ∃ (R : ℝ), 0 < R ∧ ∃ (α : ℝ), 0 ≤ α ∧ α < 1 ∧ ∃ (C : ℝ), 0 < C ∧ ∀ y : Params I G,
      dist (parameterUnpack y) (parameterUnpack q) ≤ R →
      |quadraticObjective rate y-quadraticObjective rate q|^α ≤
        C*Real.sqrt (normSq (qVelocity rate y))

theorem quadratic_parameter_limit_of_physical_local_slope {rate : ℝ} (hRate : 0 < rate)
    (hSlope : QuadraticPhysicalLocalSlope (I := I) (G := G) rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) :
    ∃ q : Params I G, Tendsto p atTop (𝓝 q) := by
  let E t := quadraticObjective rate (p t)
  let u := parameterUnpack ∘ p
  let w t := parameterUnpack (qVelocity rate (p (max 0 t)))
  obtain ⟨ts,q,hts,htop,hpq,hq⟩ := quadratic_critical_cluster hRate hp
  let z := parameterUnpack q
  obtain ⟨R,hR,α,hα,hα',C,hC,hLS⟩ := hSlope q hq
  have hMono : AntitoneOn E (Ici 0) := quadratic_energy_antitone hp
  have hEb : ∀ t ≥ (0:ℝ), 0 ≤ E t :=
    fun t _ => (mul_nonneg hRate.le (normSq_nonneg _)).trans (quadraticObjective_coercive _ _)
  obtain ⟨l,hl⟩ := MAIS.O5ExponentialAngular.antitone_tail_limit E 0 hMono ⟨0,hEb⟩
  have hlq : l = quadraticObjective rate q :=
    tendsto_nhds_unique (hl.comp htop) (((continuous_quadraticObjective rate).tendsto q).comp hpq)
  let H t := E t-quadraticObjective rate q
  have hLim : Tendsto H atTop (𝓝 0) := by simpa [H,hlq] using hl.sub_const (quadraticObjective rate q)
  have hH (t : ℝ) (ht : 1 ≤ t) : 0 ≤ H t := by
    apply sub_nonneg.mpr
    rw [← hlq]
    have h0 : 0 ≤ t := zero_le_one.trans ht
    exact le_of_tendsto hl ((eventually_ge_atTop t).mono (fun b hb => hMono h0 (h0.trans hb) hb))
  have hHu : ContinuousOn u (Ici 1) :=
    parameterUnpack.continuous.comp_continuousOn
      (hp.1.mono (Ici_subset_Ici.mpr (show (0:ℝ) ≤ 1 by norm_num)))
  have hW : Continuous w := (parameterUnpack.continuous.comp (continuous_qVelocity rate)).comp
    (hp.1.comp_continuous (continuous_const.max continuous_id) fun t => le_max_left 0 t)
  have hU (t : ℝ) (ht : 0 < t) : HasDerivAt u (w t) t := by
    change HasDerivAt u (parameterUnpack (qVelocity rate (p (max 0 t)))) t
    rw [max_eq_right ht.le]
    exact parameterUnpack.hasFDerivAt.comp_hasDerivAt t (quadratic_path_deriv hp ht)
  have hWsq (t : ℝ) (ht : 0 ≤ t) : ‖w t‖^2 = normSq (qVelocity rate (p t)) := by
    simpa only [w,max_eq_right ht] using packed_sq_norm (qVelocity rate (p t))
  have hHD (t : ℝ) (ht : 0 < t) : HasDerivAt H (-(‖w t‖)^2) t := by
    rw [hWsq t ht.le]
    exact (quadratic_energy_deriv hp ht).sub_const _
  have hLip (a b : ℝ) (ha : 1 ≤ a) (_ : a ≤ b) :
      ∃ K : ℝ≥0, LipschitzOnWith K H (Icc a b) := by
    have hCont : Continuous (fun t => ‖w t‖^2) := hW.norm.pow 2
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont.continuousOn
    let K : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
    have hd (t : ℝ) (ht : t ∈ Icc a b) := hHD t (zero_lt_one.trans_le (ha.trans ht.1))
    have hbnd (t : ℝ) (ht : t ∈ Icc a b) : ‖deriv H t‖ ≤ (K:ℝ) := by
      rw [(hd t ht).deriv,norm_neg]
      exact (hB t ht).trans (le_max_left _ _)
    refine ⟨K,(convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht => (hd t ht).differentiableAt) ?_⟩
    exact fun t ht => hbnd t ht
  have hVisit (r : ℝ) (hr : 0 < r) : ∃ᶠ t in atTop, dist (u t) z < r := by
    have hu : Tendsto (u ∘ ts) atTop (𝓝 z) := (parameterUnpack.continuous.tendsto q).comp hpq
    have hg := Metric.tendsto_nhds.mp hu r hr
    by_contra hc
    have hc' : ∀ᶠ t in atTop, ¬ dist (u t) z < r := not_frequently.mp hc
    obtain ⟨n,hn,hn'⟩ := (hg.and (htop.eventually hc')).exists
    exact hn' hn
  have hLoc : ∀ᵐ t : ℝ, 1 < t → dist (u t) z ≤ R → (H t)^α ≤ C*‖w t‖ := by
    refine .of_forall fun t ht hU => ?_
    have h := hLS (p t) hU
    change |H t|^α ≤ C*Real.sqrt (normSq (qVelocity rate (p t))) at h
    rw [abs_of_nonneg (hH t ht.le),←hWsq t (zero_le_one.trans ht.le),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have hFTC (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
      (∫ t in a..b, w t) = u b-u a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hW.intervalIntegrable a b)
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hU t (zero_lt_one.trans_le (ha.trans ht.1))
  have hMonoH : AntitoneOn H (Ici 1) := by
    intro a ha b hb hab
    have h0a : (0:ℝ) ≤ a := (show (0:ℝ) ≤ 1 by norm_num).trans (mem_Ici.mp ha)
    have h0b : (0:ℝ) ≤ b := (show (0:ℝ) ≤ 1 by norm_num).trans (mem_Ici.mp hb)
    exact sub_le_sub_right (hMono (mem_Ici.mpr h0a) (mem_Ici.mpr h0b) hab) _
  obtain ⟨q₀,hq₀⟩ := parameter_convergence_from_local_slope (u := u) (v := w) (H := H) (T := 1)
    (α := α) (R := R) (C := C) (z := z) hR hα hα' hC hHu hMonoH hH hLim hVisit hLip (.of_forall fun t ht => hHD t (zero_lt_one.trans ht))
    hLoc (fun a b _ _ => hW.intervalIntegrable a b) hFTC
  refine ⟨parameterEquiv q₀,?_⟩
  have hh := parameterEquiv.continuous.continuousAt.tendsto.comp hq₀
  exact hh.congr' (.of_forall fun t => ContinuousLinearEquiv.apply_symm_apply parameterEquiv (p t))

#print axioms quadratic_parameter_limit_of_physical_local_slope
end
end MAIS.O5Regular
