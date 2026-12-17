module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticTerminal
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight coordinate)

/-! A parameter limit of the true quadratic path is automatically
stationary. The remaining global endpoint proof needs parameter
convergence, not separate logit or stationarity assumptions. -/
open MAIS.SelectionRadial MAIS.SelectionEnergy Filter Set MeasureTheory
open scoped Topology NNReal
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

private theorem scalar_velocity_limit_zero {x v : ℝ → ℝ} {x₀ v₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hd : ∀ t > 0, HasDerivAt x (v t) t) : v₀ = 0 := by
  have hf {x v : ℝ → ℝ} {a b : ℝ} (hx : Tendsto x atTop (𝓝 a))
      (hv : Tendsto v atTop (𝓝 b)) (hd : ∀ t > 0, HasDerivAt x (v t) t) :
      ¬0 < b := by
    intro hb
    obtain ⟨U,hU⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hx 1 zero_lt_one)
    obtain ⟨V,hV⟩ := eventually_atTop.mp (hv.eventually_const_lt (show b/2 < b by linarith))
    let l := max 1 (max U V)
    let u := l+5/b
    have hpos : 0 < l := zero_lt_one.trans_le (le_max_left _ _)
    have hlu : l < u := by have hpos' :=(div_pos (by norm_num : (0:ℝ)<5) hb); dsimp [u]; linarith
    have lc : U ≤ l := (le_max_left _ _).trans (le_max_right _ _)
    have lv : V ≤ l := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope x hlu
      (fun t ht => (hd t (hpos.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hpos.trans ht.1)).differentiableAt.differentiableWithinAt)
    rw [(hd s (hpos.trans hs.1)).deriv] at he
    have hh := (lt_div_iff₀ (sub_pos.mpr hlu)).1
      (show b/2 < (x u-x l)/(u-l) from he ▸ (hV s (lv.trans hs.1.le)))
    have h1 := abs_lt.mp (by simpa only [Real.dist_eq] using hU l lc)
    have h2 := abs_lt.mp (by simpa only [Real.dist_eq] using hU u (lc.trans hlu.le))
    have h3 : b/2*(u-l)=5/2 := by dsimp [u]; field_simp; ring
    linarith
  have hn := hf hx hv hd
  have hp := hf hx.neg hv.neg (fun t ht => (hd t ht).neg)
  linarith

theorem quadratic_critical_of_parameter_limit {rate : ℝ}
    {p : ℝ → Params I G} (hp : QuadraticPath rate p)
    {p₀ : Params I G} (hlim : Tendsto p atTop (𝓝 p₀)) :
    QuadraticCritical rate p₀ := by
  let V := fun x : Params I G => -((2*rate) • x + quadraticR x)
  have hV : Continuous V := by
    change Continuous (-((2*rate) • (id : Params I G → Params I G) + quadraticR))
    exact ((continuous_id.const_smul (2*rate)).add continuous_quadraticR).neg
  have hVlim : Tendsto (fun t => V (p t)) atTop (𝓝 (V p₀)) :=
    hV.continuousAt.tendsto.comp hlim
  have hvzero : V p₀ = 0 := by
    have hcv (L : Params I G →L[ℝ] ℝ) : L (V p₀) = 0 :=
      scalar_velocity_limit_zero (L.continuous.continuousAt.tendsto.comp hlim)
        (L.continuous.continuousAt.tendsto.comp hVlim)
        (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (quadratic_path_deriv hp ht))
    apply Prod.ext
    · funext i a
      exact hcv (firstWeight i a)
    · apply Prod.ext
      · funext i a
        exact hcv (secondWeight i a)
      · funext i a
        exact hcv (outputWeight i a)
  intro d
  have hc (x : Params I G) : Continuous (fun v : Params I G => euclideanCovector v x) := by
    simp [euclideanCovector,firstWeight,secondWeight,outputWeight,coordinate,smul_eq_mul]
    fun_prop
  have hCD : Continuous (fun x : Params I G =>
      quadraticDataPartial x d + 2*rate*euclideanCovector x d) :=
    (continuous_quadraticDataPartial d).add (continuous_const.mul (hc d))
  have hL := hCD.continuousAt.tendsto.comp hlim
  have hR := (hc d).continuousAt.tendsto.comp hVlim.neg
  simp only [hvzero,neg_zero] at hR
  have hZ : euclideanCovector (0 : Params I G) d = 0 := by simp [euclideanCovector]
  rw [hZ] at hR
  have he := hL.congr' (show (fun t => quadraticDataPartial (p t) d +
      2*rate*euclideanCovector (p t) d) =ᶠ[atTop]
      (fun t => euclideanCovector (-(V (p t))) d) from by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨v,hv,hg⟩ := hp.2 t ht
    have he : v = V (p t) := hv.unique (quadratic_path_deriv hp ht)
    rw [← he]
    exact (hasDerivAt_quadraticObjective rate (p t) d).unique (hg d))
  have hderiv := tendsto_nhds_unique he hR
  simpa only [hderiv] using hasDerivAt_quadraticObjective rate p₀ d

theorem terminal_quadratic_of_parameter_limit {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) {p₀ : Params I G}
    (hlim : Tendsto p atTop (𝓝 p₀)) :
    ∃ B : Key G → ℝ, ∀ k, Tendsto (fun t => quadraticWeight (p t) k) atTop (𝓝 (B k)) :=
  terminal_quadratic_of_critical_parameter_limit hr hp hlim (quadratic_critical_of_parameter_limit hp hlim)

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadratic_critical_of_parameter_limit
#print axioms MAIS.O5Regular.terminal_quadratic_of_parameter_limit
