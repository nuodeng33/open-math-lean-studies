module

public import MAISSelectionCriticalLimit
public import MAISSelectionVariance

@[expose] public section

/-!
# O5: convergence from the baseline side of the energy landscape

At a nonzero critical point, the squared-scale derivative vanishes at scale one
and its derivative is a strictly positive tilted variance. This makes the
critical energy strictly smaller than the energy at the origin. Compactness
and criticality of all forward cluster points then give the trajectory result.
-/

open Filter MeasureTheory Set
open scoped Topology Interval BigOperators
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy
open MAIS.SelectionVariance MAIS.SelectionCriticalLimit

namespace MAIS.SelectionBaselineCollapse

noncomputable section

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

omit [Group G] in
/-- A row with a nonzero centered entry has strictly positive tilted variance. -/
theorem tiltedVariance_pos_of_center_ne_zero (z : G → ℝ) (t : ℝ) {c₀ : G}
    (hcenter : center z c₀ ≠ 0) : 0 < tiltedVariance z t := by
  letI : Nonempty G := ⟨c₀⟩
  have hwit : ∃ c, z c ≠ tiltedMean z t := by
    by_contra! hconst
    apply hcenter
    rw [show z = fun _ => tiltedMean z t from funext hconst]
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [MAIS.Decay.center, mean, Finset.sum_const, hG]
  obtain ⟨c, hc⟩ := hwit
  unfold tiltedVariance expSum
  apply div_pos _ (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    ⟨c, Finset.mem_univ c, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))⟩

theorem tableVariance_pos_of_center_ne_zero (p : Params I G) (t : ℝ)
    (h : ∃ a b c, center (rawLogits p a b) c ≠ 0) : 0 < tableVariance p t := by
  obtain ⟨a, b, c, hc⟩ := h
  have hrow : 0 < ∑ b', tiltedVariance (rawLogits p a b') t :=
    Finset.sum_pos' (fun _ _ => tiltedVariance_nonneg _ _)
      ⟨b, Finset.mem_univ b, tiltedVariance_pos_of_center_ne_zero (rawLogits p a b) t hc⟩
  unfold tableVariance tableMean
  exact div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => tiltedVariance_nonneg _ _))
    ⟨a, Finset.mem_univ a, hrow⟩) (sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos))

/-- A nonzero positive-decay Clarke-critical point lies strictly below the origin in energy. -/
theorem critical_energy_lt_baseline {rate : ℝ} (hrate : 0 < rate) {p : Params I G}
    (hp : p ≠ 0) (hcrit : 0 ∈ clarke rate p) : objective rate p < objective rate (0 : Params I G) := by
  have hv := centeredLogits_nonzero_of_critical hrate p hp hcrit
  have hslope : StrictMono (logitSlope rate p) :=
    strictMono_of_hasDerivAt_pos (hasDerivAt_logitSlope rate p)
      (fun t => tableVariance_pos_of_center_ne_zero p t hv)
  have hcritSlope : logitSlope rate p 1 = 0 := by
    have h := clarke_apply_radial rate p hcrit
    change (0 : ℝ) = 2 * logitSlope rate p 1 at h
    linarith only [h]
  let F := logitScaleObjective rate p.1 p.2.1 p.2.2
  have hF (t : ℝ) : HasDerivAt F (logitSlope rate p t) t := hasDerivAt_logitScale rate p t
  have hanti : StrictAntiOn F (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t _ => (hF t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hF t).deriv, ← hcritSlope]
    rw [interior_Icc] at ht
    exact hslope ht.2
  have hF0 : F 0 = objective rate (0 : Params I G) := logitScaleObjective_zero rate p.1 p.2.1 p.2.2
  have hF1 : F 1 = objective rate p := by
    simpa [F, objective] using logitScaleObjective_eq_decayObjective rate p.1 p.2.1 p.2.2
      (s := 1) (by norm_num)
  rw [← hF1, ← hF0]
  exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

/-- An integral Clarke trajectory that stays at or above the baseline converges
to zero. There is no assumed parameter limit in this theorem. -/
theorem tendsto_zero_of_baseline_bound (rate T : ℝ) (x v : ℝ → Params I G)
    (hx : ContinuousOn x (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt x (v t) t)
    (hflow : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (x t))
    (hFTC : ∀ u z, T ≤ u → u ≤ z → (∫ t in u..z, v t) = x z - x u)
    (hrate : 0 < rate)
    (hbase : ∀ t ≥ T, objective rate (0 : Params I G) ≤ objective rate (x t)) :
    Tendsto x atTop (𝓝 0) := by
  let S := {p : Params I G | objective rate p ≤ objective rate (x T)} ∩
    {p : Params I G | objective rate (0 : Params I G) ≤ objective rate p}
  have hS : IsCompact S :=
    (isCompact_decayObjective_sublevel hrate (objective rate (x T))).inter_right
      (isClosed_le continuous_const (continuous_objective rate))
  have hanti := objective_antitone_of_integral_velocity rate T x v hx hvel hflow hFTC
  have hstay : ∀ᶠ t in atTop, x t ∈ S :=
    (eventually_ge_atTop T).mono fun t ht => ⟨hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht, hbase t ht⟩
  refine hS.tendsto_nhds_of_unique_mapClusterPt hstay fun p hp hc => ?_
  have hcrit : 0 ∈ clarke rate p := by
    apply critical_of_cluster_of_integral_velocity rate T x v hx hvel hflow hFTC hrate.le
    intro R hR A
    have hfreq := hc.frequently (Metric.ball_mem_nhds p hR)
    obtain ⟨t, ht, htp⟩ := frequently_atTop.mp hfreq A
    exact ⟨t, ht, htp⟩
  by_contra hp0
  exact hp.2.not_gt (critical_energy_lt_baseline hrate hp0 hcrit)

#print axioms tiltedVariance_pos_of_center_ne_zero
#print axioms tableVariance_pos_of_center_ne_zero
#print axioms critical_energy_lt_baseline
#print axioms tendsto_zero_of_baseline_bound

end

end MAIS.SelectionBaselineCollapse
