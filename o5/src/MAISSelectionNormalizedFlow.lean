module

public import MAISSelectionRadialFlow
public import MAISSelectionSlowTime
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Normalization of actual finite-group ReLU Clarke trajectories. -/

open scoped BigOperators Topology Interval NNReal
open Filter MeasureTheory Set MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy
  MAIS.SelectionVariance MAIS.SelectionRadialFlow

namespace MAIS.SelectionNormalizedFlow

noncomputable section

variable {I G : Type*} [Fintype I] [Fintype G] [Group G]

omit [Group G] in
theorem euclideanCovector_symm (p q : Params I G) :
    euclideanCovector p q = euclideanCovector q p := by
  simp only [dot_coordinates, mul_comm]

omit [Group G] in
theorem normSq_smul (a : ℝ) (p : Params I G) : normSq (a • p) = a ^ 2 * normSq p := by
  exact networkSqNorm_scale p.1 p.2.1 p.2.2 a

omit [Group G] in
theorem normSq_orthogonal_sum (p q : Params I G) (h : euclideanCovector p q = 0) :
    normSq (p + q) = normSq p + normSq q := by
  calc
    _ = euclideanCovector (p + q) p + euclideanCovector (p + q) q := by
      rw [← map_add, euclideanCovector_apply_self]
    _ = euclideanCovector p (p + q) + euclideanCovector q (p + q) := by
      rw [euclideanCovector_symm (p + q) p, euclideanCovector_symm (p + q) q]
    _ = _ := by
      rw [map_add, map_add, euclideanCovector_symm q p, h]
      simp

omit [Group G] in
def radius (p : Params I G) : ℝ := Real.sqrt (normSq p)

omit [Group G] in
def direction (p : Params I G) : Params I G := (radius p)⁻¹ • p

omit [Group G] in
theorem radius_sq (p : Params I G) : radius p ^ 2 = normSq p :=
  Real.sq_sqrt (normSq_nonneg p)

omit [Group G] in
theorem radius_pos {p : Params I G} (hp : 0 < normSq p) : 0 < radius p :=
  Real.sqrt_pos_of_pos hp

omit [Group G] in
theorem radius_smul_direction {p : Params I G} (hp : 0 < normSq p) :
    radius p • direction p = p := by
  rw [direction, smul_smul, mul_inv_cancel₀ (radius_pos hp).ne', one_smul]

omit [Group G] in
theorem normSq_direction {p : Params I G} (hp : 0 < normSq p) :
    normSq (direction p) = 1 := by
  rw [direction, normSq_smul, ← radius_sq p, inv_pow, inv_mul_cancel₀]
  exact pow_ne_zero _ (radius_pos hp).ne'

omit [Group G] in
theorem hasDerivAt_radius {p : ℝ → Params I G} {w : Params I G} {t : ℝ}
    (hp : HasDerivAt p w t) (hpos : 0 < normSq (p t)) :
    HasDerivAt (fun u => radius (p u))
      (euclideanCovector w (p t) / radius (p t)) t := by
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp t (hasDerivAt_normSq hp)
  convert h using 1
  · funext u
    rfl
  · change _ = (1 / (2 * radius (p t))) * (2 * euclideanCovector w (p t))
    field_simp [(radius_pos hpos).ne']

omit [Group G] in
/-- Directional velocity is the Euclidean tangential projection of the
physical velocity divided by the radius. -/
theorem hasDerivAt_direction {p : ℝ → Params I G} {w : Params I G} {t : ℝ}
    (hp : HasDerivAt p w t) (hpos : 0 < normSq (p t)) :
    HasDerivAt (fun u => direction (p u))
      ((radius (p t))⁻¹ •
        (w - euclideanCovector w (direction (p t)) • direction (p t))) t := by
  have hn := (radius_pos hpos).ne'
  have h := ((hasDerivAt_radius hp hpos).inv hn).fun_smul hp
  refine h.congr_deriv ?_
  simp only [direction, Pi.inv_apply, map_smul, smul_eq_mul, smul_smul, sub_eq_add_neg,
    ← neg_smul, smul_add]
  congr 1
  field_simp

omit [Group G] in
theorem polar_velocity {p : ℝ → Params I G} {w : Params I G} {t : ℝ}
    (hp : HasDerivAt p w t) (hpos : 0 < normSq (p t)) :
    ∃ r' : ℝ, ∃ z' : Params I G,
      HasDerivAt (fun u => radius (p u)) r' t ∧
      HasDerivAt (fun u => direction (p u)) z' t ∧
      normSq w = r' ^ 2 + normSq (p t) * normSq z' ∧
      HasDerivAt (fun u => normSq (p u)) (2 * radius (p t) * r') t := by
  let r' := euclideanCovector w (p t) / radius (p t)
  let z' := (radius (p t))⁻¹ • w + (-r' / radius (p t) ^ 2) • p t
  have hrad : HasDerivAt (fun u => radius (p u)) r' t := hasDerivAt_radius hp hpos
  have hdir : HasDerivAt (fun u => direction (p u)) z' t :=
    (hrad.inv (radius_pos hpos).ne').fun_smul hp
  refine ⟨r', z', hrad, hdir, ?_, ?_⟩
  · have hposNear : ∀ᶠ u in 𝓝 t, 0 < normSq (p u) :=
      (hasDerivAt_normSq hp).continuousAt.eventually (lt_mem_nhds hpos)
    have hOrth := (hasDerivAt_normSq hdir).congr_of_eventuallyEq
      (hposNear.mono fun u hu => (normSq_direction hu).symm)
    have hzero := hOrth.unique (hasDerivAt_const t (1 : ℝ))
    have hz : euclideanCovector z' (direction (p t)) = 0 := by linarith
    have hsplit := (hrad.fun_smul hdir).congr_of_eventuallyEq
      (hposNear.mono fun u hu => (radius_smul_direction hu).symm)
    have hSplit_eq := hp.unique hsplit
    rw [hSplit_eq, add_comm, normSq_orthogonal_sum, normSq_smul, normSq_smul,
        normSq_direction hpos, radius_sq, mul_one]
    rw [map_smul, smul_eq_mul, euclideanCovector_symm (r' • direction (p t)) z',
      map_smul, smul_eq_mul, hz, mul_zero, mul_zero]
  · exact ((hrad.pow 2).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (radius_sq (p u)).symm)).congr_deriv (by ring)

/-- The normalized loss quotient along a trajectory is measured from the
energy at the zero parameter, with the decay term included. -/
def energyGap (rate : ℝ) (p : Params I G) : ℝ :=
  (objective rate p - objective rate (0 : Params I G)) / normSq p

def scaleDerivative (rate : ℝ) (p : Params I G) : ℝ :=
  deriv (lossQuotient rate (direction p)) (normSq p)

theorem lossQuotient_direction (rate : ℝ) (p : Params I G) (hp : 0 < normSq p) :
    lossQuotient rate (direction p) (normSq p) = energyGap rate p := by
  have h1 := logitScaleObjective_eq_decayObjective rate (direction p).1 (direction p).2.1
    (direction p).2.2 (Real.sqrt_nonneg (normSq p))
  change logitScaleObjective rate (direction p).1 (direction p).2.1 (direction p).2.2
      (radius p ^ 2) = objective rate (radius p • direction p) at h1
  rw [radius_sq, radius_smul_direction hp] at h1
  unfold lossQuotient energyGap
  rw [h1, logitScaleObjective_zero]
  rfl

theorem scaleDerivative_nonneg (rate : ℝ) (p : Params I G) (hp : 0 < normSq p) :
    0 ≤ scaleDerivative rate p := lossQuotient_deriv_nonneg rate (direction p) hp

theorem hasDerivAt_squared_radius_gap (rate : ℝ) {p : ℝ → Params I G}
    {w : Params I G} {t : ℝ} (hp : HasDerivAt p w t) (hpos : 0 < normSq (p t))
    (hflow : -euclideanCovector w ∈ clarke rate (p t)) :
    HasDerivAt (fun u => normSq (p u))
      (-4 * normSq (p t) * (energyGap rate (p t) + normSq (p t) * scaleDerivative rate (p t))) t := by
  simpa only [radius_sq, lossQuotient_direction rate (p t) hpos, scaleDerivative] using
    hasDerivAt_normSq_normalized rate hp hflow (radius_pos hpos)
      (radius_smul_direction hpos).symm

/-- The joint squared-radius and normalized-energy equations, using the
physical velocity from the original Clarke flow and its energy identity. -/
theorem hasDerivAt_energyGap_normalized (rate : ℝ) {p : ℝ → Params I G}
    {w : Params I G} {t : ℝ} (hp : HasDerivAt p w t) (hpos : 0 < normSq (p t))
    (hflow : -euclideanCovector w ∈ clarke rate (p t))
    (he : HasDerivAt (fun u => objective rate (p u)) (-normSq w) t) :
    ∃ z' : Params I G, ∃ s' : ℝ,
      HasDerivAt (fun u => direction (p u)) z' t ∧
      HasDerivAt (fun u => normSq (p u)) s' t ∧
      HasDerivAt (fun u => energyGap rate (p u))
        (-normSq z' + scaleDerivative rate (p t) * s') t ∧
      s' = -4 * normSq (p t) * (energyGap rate (p t) + normSq (p t) * scaleDerivative rate (p t)) := by
  obtain ⟨r', z', _, hz, hw, hs⟩ := polar_velocity hp hpos
  let s := normSq (p t)
  let k := 2 * radius (p t) * r'
  let δ := energyGap rate (p t)
  let j := scaleDerivative rate (p t)
  have hk : k = -4 * s * (δ + s * j) := hs.unique (hasDerivAt_squared_radius_gap rate hp hpos hflow)
  refine ⟨z', k, hz, hs, ?_, hk⟩
  have hradSq : r' ^ 2 = k ^ 2 / (4 * s) := by
    change 0 < s at hpos
    field_simp [hpos.ne']
    dsimp only [k]
    rw [mul_pow, mul_pow, radius_sq]
    ring
  have hgap : objective rate (p t) - objective rate (0 : Params I G) = δ * s :=
    (div_mul_cancel₀ _ hpos.ne').symm
  have hq := (he.sub_const (objective rate (0 : Params I G))).div hs hpos.ne'
  refine hq.congr_deriv ?_
  change ((-normSq w) * s - (objective rate (p t) - objective rate (0 : Params I G)) * k) /
    s ^ 2 = -normSq z' + j * k
  change normSq w = r' ^ 2 + s * normSq z' at hw
  change 0 < s at hpos
  rw [hw, hradSq, hgap]
  calc
    _ = -normSq z' - (k / (4 * s) + δ) * k / s := by field_simp [hpos.ne']; ring
    _ = _ := by rw [hk]; field_simp [hpos.ne']; ring

theorem ae_energyGap_normalized_on_tail (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∀ᵐ t : ℝ, T < t → 0 < normSq (p t) →
      ∃ z' : Params I G, ∃ s' : ℝ,
        HasDerivAt (fun u => direction (p u)) z' t ∧
        HasDerivAt (fun u => normSq (p u)) s' t ∧
        HasDerivAt (fun u => energyGap rate (p u))
          (-normSq z' + scaleDerivative rate (p t) * s') t ∧
        s' = -4 * normSq (p t) *
          (energyGap rate (p t) + normSq (p t) * scaleDerivative rate (p t)) := by
  filter_upwards [hvel, hflow, ae_hasDerivAt_energy_on_tail rate T p v hp hvel hflow]
    with t ht hv he hT hpos
  exact hasDerivAt_energyGap_normalized rate (ht hT) hpos (hv hT) (he hT)

/-- A quotient of Lipschitz functions is Lipschitz where the denominator
is bounded away from zero and the numerator is bounded. -/
theorem lipschitz_quotient {f g : ℝ → ℝ} {S : Set ℝ} {K L M m : ℝ≥0}
    (hf : LipschitzOnWith K f S) (hg : LipschitzOnWith L g S)
    (hM : ∀ u ∈ S, |f u| ≤ M) (hm : 0 < m) (hpos : ∀ u ∈ S, (m : ℝ) ≤ g u) :
    LipschitzOnWith (K / m + M * L / m ^ 2) (fun u => f u / g u) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hm' : 0 < (m : ℝ) := hm
  have hgu := hm'.trans_le (hpos u hu)
  have hgv := hm'.trans_le (hpos v hv)
  have hprod : (m : ℝ) ^ 2 ≤ g u * g v := by
    simpa only [pow_two] using mul_le_mul (hpos _ hu) (hpos _ hv) hm'.le hgu.le
  have hdiff : f u / g u - f v / g v =
      (f u - f v) / g u + f v * (g v - g u) / (g u * g v) := by
    field_simp [hgu.ne', hgv.ne']; ring
  simp only [Real.dist_eq, hdiff, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow]
  have hfun : |f u - f v| ≤ (K : ℝ) * |u-v| := by
    simpa only [Real.dist_eq] using hf.dist_le_mul u hu v hv
  have hden : |g v - g u| ≤ (L : ℝ) * |u-v| := by
    simpa only [Real.dist_eq, abs_sub_comm v u] using hg.dist_le_mul v hv u hu
  calc
    _ ≤ |(f u - f v) / g u| + |f v * (g v - g u) / (g u * g v)| := abs_add_le _ _
    _ = |f u - f v| / g u + |f v| * |g v - g u| / (g u * g v) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos hgu, abs_of_pos (mul_pos hgu hgv)]
    _ ≤ (↑K * |u-v|) / ↑m + (↑M * (↑L * |u-v|)) / (↑m : ℝ) ^ 2 := by
      apply add_le_add
      · exact div_le_div₀ (by positivity) hfun hm' (hpos u hu)
      · exact div_le_div₀ (by positivity)
          (mul_le_mul (hM v hv) hden (abs_nonneg _) M.coe_nonneg) (sq_pos_of_pos hm') hprod
    _ = _ := by ring

theorem lipschitzOnWith_energyGap_of_trajectory (rate : ℝ) (p : ℝ → Params I G)
    {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0} (hp : LipschitzOnWith L p (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < normSq (p t)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t => energyGap rate (p t)) (Icc a b) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.continuousOn
  have hMap : MapsTo p (Icc a b) (Metric.closedBall 0 R) := fun t ht => by
    simpa [Metric.mem_closedBall] using hR t ht
  obtain ⟨C, hC⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) rate R
  obtain ⟨C0, hC0⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) 0 R
  obtain ⟨C1, hC1⟩ := lipschitzOnWith_objective_closedBall (I := I) (G := G) 1 R
  have hE := hC.comp hp hMap
  have hN : LipschitzOnWith (C1 * L + C0 * L) (fun t => normSq (p t)) (Icc a b) := by
    convert (hC1.comp hp hMap).sub (hC0.comp hp hMap) using 1
    funext t
    simp [objective, decayObjective, normSq]
  have hF : LipschitzOnWith (C * L)
      (fun t => objective rate (p t) - objective rate (0 : Params I G)) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [Function.comp_def, Real.dist_eq, sub_sub_sub_cancel_right] using
      hE.dist_le_mul u hu v hv
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, left_mem_Icc.mpr hab⟩ hN.continuousOn
  let m : ℝ≥0 := ⟨normSq (p t₀), normSq_nonneg _⟩
  let B : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨C * L / m + B * (C1 * L + C0 * L) / m ^ 2,
    lipschitz_quotient hF hN ?_ (hpos t₀ ht₀) (fun t ht => hmin ht)⟩
  intro t ht
  exact (by simpa only [Real.norm_eq_abs] using hM t ht : _ ≤ M).trans (le_max_left _ _)

private theorem antitoneOn_of_ae_derivative_nonpos {f d : ℝ → ℝ} {T : ℝ}
    (hLip : ∀ a b, T ≤ a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b))
    (hD : ∀ᵐ t : ℝ, T < t → HasDerivAt f (d t) t ∧ d t ≤ 0) : AntitoneOn f (Ici T) := by
  intro a ha b _ hab
  obtain ⟨K, hK⟩ := hLip a b ha hab
  have hInner : ∀ᵐ t : ℝ, t ∈ Ioo a b → HasDerivAt f (d t) t := by
    filter_upwards [hD] with t ht hmem
    exact (ht (ha.trans_lt hmem.1)).1
  obtain ⟨hint, heq⟩ := SelectionSlowTime.integral_eq_sub_of_lipschitzOn hab hK hInner
  have hne : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  have hnonpos : ∀ᵐ t ∂volume.restrict (Icc a b), d t ≤ 0 := by
    filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne] with t ht ht' hta
    exact (ht (ha.trans_lt (lt_of_le_of_ne ht'.1 hta.symm))).2
  have hh := intervalIntegral.integral_mono_ae_restrict hab hint
    (intervalIntegrable_const (c := (0 : ℝ))) hnonpos
  rw [heq, intervalIntegral.integral_const, smul_zero] at hh
  exact sub_nonpos.mp hh

/-- On a positive-radius tail collapsing to zero, the exact normalized
energy gap is nonnegative and monotone. No qualitative limit theorem for
the normalized parameters is assumed. -/
theorem energyGap_antitone_of_zero_limit (rate T : ℝ) (p v : ℝ → Params I G)
    (hp : ContinuousOn p (Ici T)) (hzero : Tendsto p atTop (𝓝 0))
    (hpos : ∀ t ∈ Ici T, 0 < normSq (p t))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b - p a) :
    (∀ t ∈ Ici T, 0 ≤ energyGap rate (p t)) ∧
      AntitoneOn (fun t => energyGap rate (p t)) (Ici T) := by
  have hsubFTC {a b : ℝ} (ha : T ≤ a) (u z : ℝ) (hu : u ∈ Icc a b)
      (_ : z ∈ Icc a b) (huz : u ≤ z) := hFTC u z (ha.trans hu.1) huz
  have hAntiE : AntitoneOn (fun t => objective rate (p t)) (Ici T) := by
    intro a ha b _ hab
    obtain ⟨_, heq⟩ := integral_energy_of_integral_velocity rate T p v hp hvel hflow ha hab (hsubFTC ha)
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab
      (fun t _ => normSq_nonneg (v t))
    linarith
  have hE : Tendsto (fun t => objective rate (p t)) atTop (𝓝 (objective rate 0)) :=
    ((continuous_objective rate).tendsto 0).comp hzero
  have hd0 (t : ℝ) (ht : t ∈ Ici T) : 0 ≤ energyGap rate (p t) := by
    apply div_nonneg _ (hpos t ht).le
    apply sub_nonneg.mpr
    apply le_of_tendsto hE
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hAntiE ht (ht.trans hu) hu
  refine ⟨hd0, antitoneOn_of_ae_derivative_nonpos
    (d := deriv fun u => energyGap rate (p u)) ?_ ?_⟩
  · intro a b ha hab
    obtain ⟨K, hK⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hflow ha hab
      (hsubFTC ha)
    exact lipschitzOnWith_energyGap_of_trajectory rate p hab hK (fun u hu => hpos _ (ha.trans hu.1))
  · filter_upwards [ae_energyGap_normalized_on_tail rate T p v hp hvel hflow] with t ht htT
    have hst := hpos t htT.le
    obtain ⟨z', s', hz, hs, hd, heq⟩ := ht htT hst
    refine ⟨hd.differentiableAt.hasDerivAt, ?_⟩
    change deriv (fun u => energyGap rate (p u)) t ≤ 0
    rw [hd.deriv]
    have hj := scaleDerivative_nonneg rate (p t) hst
    have hs' : s' ≤ 0 := by
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (add_nonneg (hd0 t htT.le) (mul_nonneg hst.le hj))
    linarith [mul_nonpos_of_nonneg_of_nonpos hj hs', normSq_nonneg z']

#print axioms polar_velocity
#print axioms hasDerivAt_direction
#print axioms ae_energyGap_normalized_on_tail
#print axioms energyGap_antitone_of_zero_limit

end
end MAIS.SelectionNormalizedFlow
