module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Identification of the late faces of a perturbed quadratic gradient flow

A scalar potential on the time tail is supplied in integral form, as for an
absolutely continuous solution. Its derivative is allowed to fail to exist at
switching times. A finite set of face gradients gives a positive gap away from
the flat faces. A trajectory along which the scalar potential tends to zero
must reach zero in finite time and then occupy flat faces almost everywhere.
-/

open Filter MeasureTheory Set
open scoped Topology Interval InnerProductSpace NNReal

namespace MAIS.SelectionRelativeFlow

/-- Fundamental theorem for a real Lipschitz curve with an a.e. derivative.
Differentiate its translated integral in two ways. This argument permits an
uncountable set of nondifferentiability times. -/
theorem lipschitz_integral_deriv_eq_sub {p : ℝ → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K p) (hdiff : ∀ᵐ t : ℝ, DifferentiableAt ℝ p t)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (deriv p) volume a b ∧
      (∫ t in a..b, deriv p t) = p b - p a := by
  let μ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc a b)))
  have htrans : ∀ᵐ t ∂μ, HasDerivAt (fun u : ℝ => p (t + u)) (deriv p t) 0 := by
    filter_upwards [ae_restrict_of_ae (s := Ioc a b) hdiff] with t ht
    have h := ht.hasDerivAt
    have ht' : HasDerivAt p (deriv p t) (t + 0) := by simpa using h
    simpa [Function.comp_def] using ht'.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
  have htint : Integrable (fun t => p (t + 0)) μ := by
    change IntegrableOn (fun t => p (t + 0)) (Ioc a b) volume
    simpa only [add_zero] using (hlip.continuous.intervalIntegrable a b).1
  have hdom := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (F := fun (u t : ℝ) => p (t + u)) (bound := fun _ => (K : ℝ))
    (s := Set.univ) univ_mem
    (.of_forall fun u => (hlip.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    htint (measurable_deriv p).aestronglyMeasurable
    (.of_forall fun t => by
      simpa [Function.comp_def] using hlip.comp ((IsometryEquiv.addLeft t).isometry.lipschitzWith)
      )
    (integrable_const _) htrans
  have hder (x : ℝ) : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..(x + u), p t) (p x) 0 := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hlip.continuous.intervalIntegrable 0 (x + 0))
      hlip.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hlip.continuous.continuousAt
    simpa [Function.comp_def] using hi.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x)
  have hfun : (fun u : ℝ => ∫ t, p (t + u) ∂μ) =
      (fun u : ℝ => (∫ t in (0 : ℝ)..(b + u), p t) - ∫ t in (0 : ℝ)..(a + u), p t) := by
    funext u
    rw [intervalIntegral.integral_interval_sub_left (hlip.continuous.intervalIntegrable 0 _)
      (hlip.continuous.intervalIntegrable 0 _), ← intervalIntegral.integral_comp_add_right p,
      intervalIntegral.integral_of_le hab]
  have hA := hdom.2
  rw [hfun] at hA
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hdom.1, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  exact hA.unique ((hder b).sub (hder a))

/-- A function and a branch with which it agrees on a set of times have the
same derivative almost everywhere on that set, wherever both derivatives exist.
No measurability or interval decomposition of the time set is necessary. -/
theorem ae_deriv_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ → E} (s : Set ℝ) (h : EqOn p q s) :
    ∀ᵐ t : ℝ, t ∈ s → DifferentiableAt ℝ p t → DifferentiableAt ℝ q t →
      deriv p t = deriv q t := by
  filter_upwards [(countable_setOf_isolated_right_within (s := s)).ae_notMem volume]
    with t ht
  intro hs hp hq
  have hne : 𝓝[s ∩ Ioi t] t ≠ ⊥ := fun he => ht ⟨hs, he⟩
  have hu : UniqueDiffWithinAt ℝ (s ∩ Ioi t) t := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    have hdel : (s ∩ Ioi t) \ {t} = s ∩ Ioi t := by ext x; simp
    rw [hdel]
    exact ⟨hne⟩
  apply UniqueDiffWithinAt.eq_deriv _ hu hp.hasDerivAt.hasDerivWithinAt
  exact hq.hasDerivAt.hasDerivWithinAt.congr (fun x hx => h hx.1) (h hs)

/-- A continuous selection among finitely many a.e. differentiable branches
inherits the derivative of its current branch almost everywhere, even if the
selection map switches on a time set with infinitely many components. -/
theorem ae_hasDerivAt_finite_selection {F : Type*} [Fintype F]
    (face : ℝ → F) (f : F → ℝ → ℝ) (p : ℝ → ℝ)
    (hcont : Continuous p) (hsel : ∀ t, p t = f (face t) t)
    (hdiff : ∀ i, ∀ᵐ t : ℝ, DifferentiableAt ℝ (f i) t) :
    ∀ᵐ t : ℝ, HasDerivAt p (deriv (f (face t)) t) t := by
  have hpair (i j : F) : ∀ᵐ t : ℝ, f i t = f j t →
      DifferentiableAt ℝ (f i) t → DifferentiableAt ℝ (f j) t →
      deriv (f i) t = deriv (f j) t :=
    ae_deriv_eq_of_eqOn {t | f i t = f j t} (fun _ h => h)
  filter_upwards [ae_all_iff.2 hdiff, ae_all_iff.2 (fun i => ae_all_iff.2 (hpair i))]
    with t ht hequal
  apply hasDerivAt_iff_tendsto_slope.2
  intro U hU
  change ∀ᶠ u in 𝓝[≠] t, slope p t u ∈ U
  have hbranch (i : F) : ∀ᶠ u in 𝓝[≠] t, face u = i → slope p t u ∈ U := by
    by_cases hi : f i t = f (face t) t
    · have hd := (ht i).hasDerivAt
      rw [hequal i (face t) hi (ht _) (ht _)] at hd
      filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd) hU] with u hu hfu
      change slope (f i) t u ∈ U at hu
      simpa only [slope, hsel u, hfu, hsel t, hi] using hu
    · have hni : f i t - p t ≠ 0 := sub_ne_zero.mpr (by simpa [hsel t] using hi)
      have hn : ∀ᶠ u in 𝓝 t, f i u ≠ p u := by
        simpa [sub_ne_zero] using ((ht i).continuousAt.sub hcont.continuousAt).tendsto.eventually_ne hni
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with u hu hfu
      exact (hu (by rw [hsel u, hfu])).elim
  filter_upwards [(eventually_all_finite Set.finite_univ).2 (fun i _ => hbranch i)] with u hu
  exact hu _ (Set.mem_univ _) rfl

/-- A monotone scalar limit cannot be approached forever from below if its
time derivative has a positive lower bound whenever the value is negative.
The interval identity is the integral formulation of the scalar equation. -/
theorem eventually_eq_zero_of_flat_deriv (p : ℝ → ℝ) (T c : ℝ) (hc : 0 < c)
    (hlim : Tendsto p atTop (𝓝 0))
    (hint : ∀ a b, T ≤ a → a ≤ b → IntervalIntegrable (deriv p) volume a b)
    (hFTC : ∀ a b, T ≤ a → a ≤ b → (∫ t in a..b, deriv p t) = p b - p a)
    (hder : ∀ᵐ t : ℝ, T ≤ t → 0 ≤ deriv p t ∧ (p t < 0 → c ≤ deriv p t)) :
    ∃ S ≥ T, ∀ t ≥ S, p t = 0 := by
  have hmono {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) : p a ≤ p b := by
    have hd : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv p := by
      change ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv p t
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hder] with t ht hmem
      exact (ht (ha.trans hmem.1)).1
    have hnon := intervalIntegral.integral_nonneg_of_ae_restrict hab hd
    rw [hFTC a b ha hab] at hnon
    linarith
  have hnonpos {a : ℝ} (ha : T ≤ a) : p a ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop a] with b hb
    exact hmono ha hb
  suffices hex : ∃ S ≥ T, p S = 0 by
    obtain ⟨S, hS, hpS⟩ := hex
    exact ⟨S, hS, fun t ht => le_antisymm (hnonpos (hS.trans ht)) (hpS ▸ hmono hS ht)⟩
  by_contra! hn
  let b := T + (1 - p T) / c
  have hb : T ≤ b := by
    dsimp [b]
    have := hnonpos (a := T) le_rfl
    exact le_add_of_nonneg_right (div_nonneg (by linarith) hc.le)
  have hlow : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Icc T b)] deriv p := by
    change ∀ᵐ t ∂volume.restrict (Icc T b), c ≤ deriv p t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hder] with t ht hmem
    exact (ht hmem.1).2 ((hnonpos hmem.1).lt_of_ne (hn t hmem.1))
  have hh := intervalIntegral.integral_mono_ae_restrict hb
    (intervalIntegrable_const (c := c)) (hint T b le_rfl hb) hlow
  rw [intervalIntegral.integral_const, hFTC T b le_rfl hb] at hh
  have hbc : (b - T) * c = 1 - p T := by
    simp [b, div_mul_cancel₀ _ hc.ne']
  change (b - T) * c ≤ p b - p T at hh
  rw [hbc] at hh
  linarith [hnonpos hb]

/-- A continuous real-valued selection of finitely many uniformly Lipschitz
branches on the time line has their same Lipschitz bound. Continuous induction
across an interval handles arbitrary repetitions of faces. -/
theorem lipschitz_finite_selection {F : Type*} [Fintype F] {K : ℝ≥0}
    (face : ℝ → F) (f : F → ℝ → ℝ) (p : ℝ → ℝ)
    (hcont : Continuous p) (hsel : ∀ t, p t = f (face t) t)
    (hlip : ∀ i, LipschitzWith K (f i)) : LipschitzWith K p := by
  have localBound (x : ℝ) : ∀ᶠ z in 𝓝 x, dist (p z) (p x) ≤ K * dist z x := by
    have hi (i : F) : ∀ᶠ z in 𝓝 x, face z = i → dist (p z) (p x) ≤ K * dist z x := by
      by_cases he : f i x = p x
      · exact .of_forall fun z hz => by
          rw [← he, hsel z, hz]
          exact (hlip i).dist_le_mul z x
      · have hne : f i x - p x ≠ 0 := sub_ne_zero.mpr he
        have hn : ∀ᶠ z in 𝓝 x, f i z ≠ p z := by
          simpa [sub_ne_zero] using
            ((hlip i).continuous.continuousAt.sub hcont.continuousAt).tendsto.eventually_ne hne
        filter_upwards [hn] with z hz hface
        exact (hz (by rw [hsel z, hface])).elim
    filter_upwards [(eventually_all_finite Set.finite_univ).2 (fun i _ => hi i)] with z hz
    exact hz _ (Set.mem_univ _) rfl
  have seg (a b : ℝ) (hab : a ≤ b) : dist (p b) (p a) ≤ K * (b - a) := by
    let s := {z : ℝ | dist (p z) (p a) ≤ K * (z - a)}
    have hs : IsClosed s := isClosed_le (hcont.dist continuous_const)
       (continuous_const.mul (continuous_id.sub continuous_const))
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_exists_gt (s := s) (a := a) (b := b)
      (by simp [s]) _ (right_mem_Icc.2 hab)
    rintro x ⟨hx, _⟩ y hy
    obtain ⟨z, hz, hxy⟩ := ((localBound x).filter_mono nhdsWithin_le_nhds |>.and
      (Ioc_mem_nhdsGT hy)).exists
    refine ⟨z, ?_, hxy⟩
    change dist (p x) (p a) ≤ K * (x - a) at hx
    change dist (p z) (p a) ≤ K * (z - a)
    rw [Real.dist_eq z x, abs_of_nonneg (sub_nonneg.mpr hxy.1.le)] at hz
    nlinarith [dist_triangle (p z) (p x) (p a)]
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rcases le_total a b with hab | hba
  · rw [dist_comm (p a) (p b), Real.dist_eq a b, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact seg a b hab
  · rw [Real.dist_eq a b, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact seg b a hba

/-- Every member of a finite family of vectors either vanishes or has norm
at least a common positive constant, including the all-zero family. -/
theorem exists_positive_face_gap {F E : Type*} [Fintype F] [NormedAddCommGroup E]
    (b : F → E) : ∃ d : ℝ, 0 < d ∧ ∀ i, b i ≠ 0 → d ≤ ‖b i‖ := by
  classical
  let s := Finset.univ.filter fun i => b i ≠ 0
  by_cases hs : s.Nonempty
  · obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun i => ‖b i‖) hs
    have hj' : b j ≠ 0 := (Finset.mem_filter.mp hj).2
    exact ⟨‖b j‖, norm_pos_iff.mpr hj', fun i hi =>
      hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  · exact ⟨1, zero_lt_one, fun i hi =>
      (hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).elim⟩

/-- A perturbation smaller than half the minimum nonzero face norm preserves
a uniform lower bound for the first-order potential's derivative. -/
theorem face_derivative_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b e : E) {d : ℝ} (hd : 0 < d) (hb : d ≤ ‖b‖) (he : ‖e‖ ≤ d / 2) :
    d ^ 2 / 2 ≤ ⟪b, b + e⟫_ℝ := by
  rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hc := (abs_le.mp (abs_real_inner_le_norm b e)).1
  have hm := mul_le_mul_of_nonneg_left he (norm_nonneg b)
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (norm_nonneg b) hd.le)]

/-- Once the scalar potential is identically zero, its derivative is zero on
the open tail. The derivative gap then identifies the actual occupied faces. -/
theorem ae_eventually_flat_of_deriv_gap {F E : Type*} [Fintype F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (face : ℝ → F) (b : F → E) (err : ℝ → E) (p : ℝ → ℝ) (T : ℝ)
    (herr : Tendsto err atTop (𝓝 0)) (hlim : Tendsto p atTop (𝓝 0))
    (hint : ∀ a z, T ≤ a → a ≤ z → IntervalIntegrable (deriv p) volume a z)
    (hFTC : ∀ a z, T ≤ a → a ≤ z → (∫ t in a..z, deriv p t) = p z - p a)
    (hflat : ∀ t ≥ T, b (face t) = 0 → p t = 0)
    (hvel : ∀ᵐ t : ℝ, T ≤ t →
      deriv p t = ⟪b (face t), b (face t) + err t⟫_ℝ) :
    ∃ S ≥ T, (∀ t ≥ S, p t = 0) ∧ (∀ᵐ t : ℝ, S < t → b (face t) = 0) := by
  obtain ⟨d, hd, hb⟩ := exists_positive_face_gap b
  have hevent : ∀ᶠ t in atTop, ‖err t‖ < d / 2 := by
    exact (tendsto_zero_iff_norm_tendsto_zero.mp herr).eventually_lt_const (half_pos hd)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hevent
  let L := max T A
  have hTL : T ≤ L := le_max_left _ _
  have hg : ∀ᵐ t : ℝ, L ≤ t → 0 ≤ deriv p t ∧
      (p t < 0 → d ^ 2 / 2 ≤ deriv p t) := by
    filter_upwards [hvel] with t ht hLt
    have hTt := hTL.trans hLt
    rw [ht hTt]
    by_cases hz : b (face t) = 0
    · simp [hz, hflat t hTt hz]
    · have hpos := face_derivative_gap _ _ hd (hb _ hz)
          (hA t ((le_max_right T A).trans hLt)).le
      exact ⟨(by positivity : 0 ≤ d ^ 2 / 2).trans hpos, fun _ => hpos⟩
  obtain ⟨S, hLS, hconst⟩ := eventually_eq_zero_of_flat_deriv p L (d ^ 2 / 2)
    (by positivity) hlim (fun a z h => hint a z (hTL.trans h))
    (fun a z h => hFTC a z (hTL.trans h)) hg
  refine ⟨S, hTL.trans hLS, hconst, ?_⟩
  filter_upwards [hvel] with t ht hSt
  have hLt := hLS.trans hSt.le
  have heq : p =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hSt] with u hu
    exact hconst u hu.le
  have hz : deriv p t = 0 := by simp [heq.deriv_eq]
  by_contra hbne
  have hpos := face_derivative_gap _ _ hd (hb _ hbne)
    (hA t ((le_max_right T A).trans hLt)).le
  rw [← ht (hTL.trans hLt), hz] at hpos
  linarith [sq_pos_of_pos hd]

/-- The first-order potential selects among the actual linear face formulas.
For a Lipschitz potential along the path, the branch chain rule, integral
identity, and finite uniform derivative gap are all conclusions of the proof. -/
theorem ae_eventually_flat_of_piecewise_linear_flow {F E : Type*} [Fintype F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (face : ℝ → F) (b : F → E) (v err : ℝ → E) (p : ℝ → ℝ) (T : ℝ)
    {K : ℝ≥0} (hlip : LipschitzWith K p)
    (hval : ∀ t, p t = ⟪b (face t), v t⟫_ℝ)
    (hv : Tendsto v atTop (𝓝 0)) (he : Tendsto err atTop (𝓝 0))
    (hdiff : ∀ᵐ t : ℝ, DifferentiableAt ℝ v t)
    (hvel : ∀ᵐ t : ℝ, T ≤ t → HasDerivAt v (b (face t) + err t) t) :
    ∃ S ≥ T, (∀ t ≥ S, p t = 0) ∧ (∀ᵐ t : ℝ, S < t → b (face t) = 0) := by
  let f (i : F) (t : ℝ) : ℝ := innerSL ℝ (b i) (v t)
  have hsel : ∀ t, p t = f (face t) t := hval
  have hd (i : F) : ∀ᵐ t : ℝ, DifferentiableAt ℝ (f i) t := by
    filter_upwards [hdiff] with t ht
    exact (innerSL ℝ (b i)).differentiableAt.comp t ht
  have hbranch := ae_hasDerivAt_finite_selection face f p hlip.continuous hsel hd
  have hp := hbranch.mono fun t ht => ht.differentiableAt
  have hlim : Tendsto p atTop (𝓝 0) := by
    intro U hU
    change ∀ᶠ t in atTop, p t ∈ U
    have hu (i : F) : ∀ᶠ t in atTop, f i t ∈ U := by
      have h : Tendsto (f i) atTop (𝓝 (innerSL ℝ (b i) (0 : E))) :=
        (innerSL ℝ (b i)).continuous.continuousAt.tendsto.comp hv
      rw [map_zero] at h
      exact h hU
    filter_upwards [(eventually_all_finite Set.finite_univ).2 (fun i _ => hu i)] with t ht
    exact hsel t ▸ ht (face t) (Set.mem_univ _)
  apply ae_eventually_flat_of_deriv_gap face b err p T he hlim
    (fun _ _ _ hab => (lipschitz_integral_deriv_eq_sub hlip hp hab).1)
    (fun _ _ _ hab => (lipschitz_integral_deriv_eq_sub hlip hp hab).2)
    (fun t _ hz => by simp [hval t, hz])
  filter_upwards [hvel, hbranch] with t ht hp' hT
  have h := (innerSL ℝ (b (face t))).hasFDerivAt.comp_hasDerivAt t (ht hT)
  exact hp'.deriv.trans h.deriv

#print axioms lipschitz_integral_deriv_eq_sub
#print axioms ae_deriv_eq_of_eqOn
#print axioms ae_hasDerivAt_finite_selection
#print axioms lipschitz_finite_selection
#print axioms eventually_eq_zero_of_flat_deriv
#print axioms ae_eventually_flat_of_deriv_gap
#print axioms ae_eventually_flat_of_piecewise_linear_flow

end MAIS.SelectionRelativeFlow
