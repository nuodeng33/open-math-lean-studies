module

public import StructureCompetition.SharedReadout.WeightedCover

/-!
# The leading constant for the restricted shared width

SHARED-READOUT.md equation (2). The lower limit only requires the
two-dimensional incidence hypotheses. The upper limit applies if
the angular density is continuous almost everywhere. In particular
it applies when the exceptional set is finite.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem width_tendsto_zero {V W : Space E} {A : Set (Space E)}
    (h : V ≤ W) (hd : Module.finrank ℝ V + 2 = Module.finrank ℝ W)
    (ha : extendsThrough V W A) : Tendsto (width W A) atTop (𝓝 0) := by
  have hr : Tendsto radius atTop (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := π/2)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    unfold radius
    simpa only [div_div] using h'
  have hs := (continuous_sin.tendsto _).comp hr
  rw [sin_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (width_nonneg W A)) ((eventually_gt_atTop 0).mono fun _ hk =>
      width_upper h hd ha hk)

variable (F : SharedFamily E)

theorem family_limit_zero : Tendsto (width F.W F.A) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (width_nonneg _ _ k),?_⟩
  intro b hb
  have hr' : Tendsto (fun n : ℕ => (π/2)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hr'.eventually (gt_mem_nhds hb),eventually_gt_atTop 0] with k hk hk'
  choose T hT hV hz using fun i : Fin k => F.through _
    (direction_mem F.frame (midpointNode 0 (radius k) i.val)).2
  apply lt_of_le_of_lt (width_le_worst F.W (fun i => (⟨T i,hT i⟩ : F.A))) _
  have hu : worst F.W T ≤ sin (radius k) := by
    apply worst_from_circle F.sub F.frame hV (sin_radius_pos hk').le
    intro t ht
    obtain ⟨i,hi⟩ := direction_mesh hk' ht
    refine ⟨i,?_⟩
    rw [loss_incident F.frame (hz i)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((loss_le_norm _ _).trans_eq
      (tangent_unit _ _))).trans hi
  change π / 2 / k < b at hk
  rw [div_div] at hk
  exact (hu.trans (Real.sin_le (radius_pos hk').le)).trans_lt hk

theorem leading_lower {b : ℝ} (hb : b < mass (density F) π / 2) :
    ∀ᶠ k : ℕ in atTop, b < (k:ℝ) * width F.W F.A k := by
  have he : (2*b)*1 < mass (fun t => density F t * 1) π := by
    simp only [mul_one]
    linarith
  obtain ⟨n,a,ha,ha',h⟩ := select_score F (continuous_const (y := (1:ℝ))) he
  obtain ⟨r,hr,hw⟩ := weighted_cover F n ha ha' (continuous_const (y := (1:ℝ)))
    (fun _ => zero_le_one)
  filter_upwards [(family_limit_zero F).eventually (gt_mem_nhds hr),
    eventually_gt_atTop 0] with k hsmall hk
  obtain ⟨T,hT⟩ := optimal_list F.W (family_exists F.through) hk
  choose c hc using fun i => closest_exists F.frame (T i).val
  have hu := hw hk (fun i => (T i).val) (fun i => (T i).property) c hc (hT.trans_lt hsmall)
  rw [hT,empirical_one hk] at hu
  have h' := lt_of_mul_lt_mul_right (h.trans_le hu) (by positivity)
  linarith

/-- The normalized minimum over k actual readout spaces converges to
one half of the exact-incidence integral in the restricted closure. -/
theorem leading_constant (hF : regularDensity F) :
    Tendsto (fun k : ℕ => (k:ℝ) * width F.W F.A k) atTop (𝓝 (mass (density F) π / 2)) :=
  tendsto_order.mpr ⟨fun _ h => leading_lower F h,fun _ h => leading_upper F hF h⟩

theorem leading_constant_of_finite
    (hF : {t ∈ Icc (0:ℝ) π | ¬ ContinuousAt (density F) t}.Finite) :
    Tendsto (fun k : ℕ => (k:ℝ) * width F.W F.A k) atTop
      (𝓝 ((∫ t in (0:ℝ)..π, density F t)/2)) :=
  leading_constant F (regular_of_finite F hF)

end
end StructureCompetition.SharedReadout
