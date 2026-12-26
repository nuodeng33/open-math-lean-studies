module
public import StructureCompetition.Angular.ExactAngle
public import StructureCompetition.Angular.SixSurjective
public import StructureCompetition.Angular.EuclideanArcMetric
public import StructureCompetition.Angular.AlternatingBands
public import StructureCompetition.Angular.SectorComponents
public import StructureCompetition.Angular.SectorOutputs

/-! Chapter 9, ANGULAR §3. The two distinguished cones are closed outputs
of genuine components of the sextic's stable core; neither a sampled angle
list nor an assumption specifying the components is used. -/
@[expose] public section
namespace StructureCompetition.Angular
open Real Set Filter Topology
noncomputable section
variable {η : ℝ} {φ : ℝ → ℝ}

theorem SixLift.reflected_ascent (h : SixLift η φ) :
    StrictAntiOn φ (Icc (bend+π/2) π) := by
  intro x hx y hy hxy
  have hx' : x-π/2 ∈ Icc bend (π/2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : y-π/2 ∈ Icc bend (π/2) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have H := h.final_ascent hx' hy' (show x-π/2 < y-π/2 by linarith)
  have sx := h.reflect (x-π/2)
  have sy := h.reflect (y-π/2)
  rw [sub_add_cancel] at sx sy
  linarith

theorem SixLift.actual_long_outputs (h : SixLift η φ) :
    ∃ C D : ConnectedComponents (stableCore (sextic η)),
      closure (sextic η '' stableComponentSet (sextic η) C) = arcCone (φ bend) (2*π) ∧
      closure (sextic η '' stableComponentSet (sextic η) D) = arcCone 0 (2*π-φ bend) := by
  have L : MonotonePiece φ bend (π/2) := ⟨bend_half, Or.inl h.final_ascent⟩
  have R : MonotonePiece φ (bend+π/2) π := ⟨by linarith only [bend_half], Or.inr h.reflected_ascent⟩
  have hpi : φ π=0 := by simpa [h.start] using h.periodic 0
  have hm : IsLocalMax φ (π/2) := Filter.Eventually.of_forall fun t => by
    simpa [h.vertical] using (h.sweep t).2
  have hz : IsLocalMin φ π := Filter.Eventually.of_forall fun t => by
    simpa [hpi] using (h.sweep t).1
  have hr : IsLocalMax φ (bend+π/2) := by
    have ht : Tendsto (fun t : ℝ => t-π/2) (𝓝 (bend+π/2)) (𝓝 bend) := by
      have hf : Continuous (fun t : ℝ => t-π/2) := continuous_id.sub continuous_const
      simpa using (hf.tendsto (bend+π/2))
    filter_upwards [ht.eventually h.local_min] with t hmin
    have hh := h.reflect (t-π/2)
    rw [sub_add_cancel] at hh
    rw [h.reflect]
    linarith
  let q : Pieces φ 0 := ⟨(bend,π/2),⟨⟨⟨bend_pos.le,by linarith [bend_half,pi_pos]⟩,Or.inl h.local_min⟩,
    ⟨⟨by linarith [pi_pos],by linarith [pi_pos]⟩,Or.inr hm⟩,L.1,
    fun t ht he => L.sweeps.2 t ht he.2⟩⟩
  let p : Pieces φ 0 := ⟨(bend+π/2,π),⟨⟨⟨by linarith [bend_pos,pi_pos],by linarith [bend_half,pi_pos]⟩,Or.inr hr⟩,
    ⟨⟨pi_pos.le,by linarith [pi_pos]⟩,Or.inl hz⟩,R.1,
    fun t ht he => R.sweeps.2 t ht he.2⟩⟩
  obtain ⟨e,he⟩ := h.data.sector_equiv h.threshold.2 (h.start.trans h.ends.1.symm)
  refine ⟨e q,e p,?_,?_⟩
  · rw [← he q]
    change closure (sextic η '' sector bend (π/2)) = _
    rw [h.data.monotone_arc L,h.vertical,min_eq_left (h.sweep bend).2,
      max_eq_right (h.sweep bend).2]
  · rw [← he p]
    change closure (sextic η '' sector (bend+π/2) π) = _
    rw [h.data.monotone_arc R,h.reflect,hpi,
      min_eq_right (by linarith [(h.sweep bend).2]),max_eq_left (by linarith [(h.sweep bend).2])]

theorem SixLift.two_actual_outputs_cover (h : SixLift η φ) :
    ∃ C D : ConnectedComponents (stableCore (sextic η)),
      closure (sextic η '' stableComponentSet (sextic η) C) ∪
      closure (sextic η '' stableComponentSet (sextic η) D) = univ := by
  obtain ⟨C,D,hC,hD⟩ := h.actual_long_outputs
  refine ⟨C,D,?_⟩
  rw [hC,hD]
  exact (EuclideanArcMetric.two_long_outputs
    (show 0≤φ bend by linarith only [h.angle_bounds.1,pi_pos]) h.angle_bounds.2.le h.cosine).2.2

theorem SixLift.two_menu_exact (h : SixLift η φ) {K : Set ℂ}
    (hk : IsCompact K) (hn : K.Nonempty) : W_M (sextic η) K 2 = 0 := by
  classical
  obtain ⟨C,D,hcover⟩ := h.two_actual_outputs_cover
  let S := fun k => sextic η '' stableComponentSet (sextic η) k
  let : Nonempty (ConnectedComponents (stableCore (sextic η))) := ⟨C⟩
  let := h.data.finite_components h.threshold.2
  change W S K 2 = 0
  apply le_antisymm
  · apply (W_le_iff_closed_nbhd_cover S hk hn (by decide : 1≤2) 0).2
    refine ⟨{C,D},Finset.insert_nonempty _ _,?_,?_⟩
    · calc
        ({C,D} : Finset _).card ≤ ({D} : Finset _).card+1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    · intro z _
      have hz : z ∈ closure (S C) ∪ closure (S D) := by rw [show closure (S C) ∪ closure (S D)=univ from hcover]; exact Set.mem_univ _
      rcases hz with hz|hz
      · exact Set.mem_iUnion₂.mpr ⟨C,by simp, (Metric.infDist_zero_of_mem hz).le⟩
      · exact Set.mem_iUnion₂.mpr ⟨D,by simp, (Metric.infDist_zero_of_mem hz).le⟩
  · exact (W_inf_nonneg S hk hn).trans (W_inf_le_W S hk hn
      (fun k => (stableComponentSet_nonempty (sextic η) k).image _) (by decide))


/-- No missing branch: every component of the actual stable core has
closed output inside one of the two distinguished cones. -/
theorem SixLift.all_outputs_dominated (h : SixLift η φ)
    (C : ConnectedComponents (stableCore (sextic η))) :
    closure (sextic η '' stableComponentSet (sextic η) C) ⊆ arcCone 0 (2*π-φ bend) ∨
    closure (sextic η '' stableComponentSet (sextic η) C) ⊆ arcCone (φ bend) (2*π) := by
  obtain ⟨e,he⟩ := h.data.sector_equiv h.threshold.2 (h.start.trans h.ends.1.symm)
  obtain ⟨q,rfl⟩ := e.surjective C
  have H := h.data.piece_maximal q
  have hfirst (x) (hx : x∈Icc (0:ℝ) bend) : φ x ≤ 2*π-φ bend := by
    by_cases hz : x=0
    · rw [hz,h.start]; linarith only [(h.sweep bend).2]
    have ho := h.first (show x∈Ioo (0:ℝ) (π/4) from
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hz),hx.2.trans_lt bend_lt⟩)
    linarith only [ho.2,h.angle_bounds.2]
  obtain Hlow|Hhigh := AlternatingBands.low_or_high bend_pos bend_half h.periodic h.reflect
    hfirst h.final_ascent h.local_min q.property.1.1.1 q.property.2.2.1
    (by simpa using q.property.2.1.1.2) H.1.sweeps.2
  · left
    rw [←he q]
    change closure (sextic η '' sector q.val.1 q.val.2) ⊆ _
    rw [h.data.monotone_arc H.1]
    apply cone_mono
    apply Set.Icc_subset_Icc
    · exact le_min (h.sweep _).1 (h.sweep _).1
    · exact max_le (Hlow _ (left_mem_Icc.mpr H.1.1.le)) (Hlow _ (right_mem_Icc.mpr H.1.1.le))
  · right
    rw [←he q]
    change closure (sextic η '' sector q.val.1 q.val.2) ⊆ _
    rw [h.data.monotone_arc H.1]
    apply cone_mono
    apply Set.Icc_subset_Icc
    · exact le_min (Hhigh _ (left_mem_Icc.mpr H.1.1.le)) (Hhigh _ (right_mem_Icc.mpr H.1.1.le))
    · exact max_le (h.sweep _).2 (h.sweep _).2

/-- Exact error of the best single stable component on the *original*
Euclidean unit sphere. In particular this is not a sampled or angular
surrogate and quantifies over all components. -/
theorem SixLift.one_menu_exact (h : SixLift η φ) :
    W_M (sextic η) (Metric.sphere (0:ℂ) 1) 1 =
      Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2) := by
  classical
  let K := Metric.sphere (0:ℂ) 1
  let S := fun k => sextic η '' stableComponentSet (sextic η) k
  let w := Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2)
  have hk : IsCompact K := isCompact_sphere ..
  have hn : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hs : K={z : ℂ | ‖z‖=1} := by ext z; simp [K]
  obtain ⟨C,D,hC,hD⟩ := h.actual_long_outputs
  let : Nonempty (ConnectedComponents (stableCore (sextic η))) := ⟨C⟩
  have H := EuclideanArcMetric.two_long_outputs (show 0≤φ bend by
    linarith only [h.angle_bounds.1,pi_pos]) h.angle_bounds.2.le h.cosine
  have HA : IsGreatest ((fun z : ℂ => Metric.infDist z (arcCone (φ bend) (2*π))) '' K) w := by
    rw [hs]; exact H.1
  have HB : IsGreatest ((fun z : ℂ => Metric.infDist z (arcCone 0 (2*π-φ bend))) '' K) w := by
    rw [hs]; exact H.2.1
  change W S K 1 = w
  apply le_antisymm
  · refine (W_le_menuErr S hk hn {C} (Finset.singleton_nonempty C) (by simp)).trans ?_
    apply (menuErr_le_iff S hn {C} (Finset.singleton_nonempty C) w hk).2
    intro z hz
    simp only [menuPointErr, Finset.inf'_singleton,strategyErr,closedAttainable,S,hC]
    exact HA.2 ⟨z,hz,rfl⟩
  · apply le_csInf (W_set_nonempty S K le_rfl)
    rintro _ ⟨T,hT,hcard,rfl⟩
    obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hT))
    have hne : (closure (S k)).Nonempty := ((stableComponentSet_nonempty _ k).image _).closure
    have liftLower (A : Set ℂ) (ha : closure (S k) ⊆ A)
        (hh : IsGreatest ((fun z : ℂ => Metric.infDist z A) '' K) w) :
        w ≤ menuErr S K {k} hT := by
      obtain ⟨z,hz,he⟩ := hh.1
      refine le_trans ?_ (menuPointErr_le_menuErr S hk {k} hT hz)
      simp only [menuPointErr, Finset.inf'_singleton,strategyErr,closedAttainable]
      rw [←he]
      exact Metric.infDist_le_infDist_of_subset ha hne
    rcases h.all_outputs_dominated k with hl|hr
    · exact liftLower _ hl HB
    exact liftLower _ hr HA

/-- ANGULAR §3, Eq. (2) sextic witness and exact two-menu/one-menu errors,
for every positive parameter (not a singular limiting map). -/
theorem sextic_menu_values {η : ℝ} (hη : 0 < η) :
    W_M (sextic η) (Metric.sphere (0:ℂ) 1) 2 = 0 ∧
    W_M (sextic η) (Metric.sphere (0:ℂ) 1) 1 =
      Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2) := by
  obtain ⟨φ,hφ⟩ := six_exists hη
  exact ⟨hφ.two_menu_exact (isCompact_sphere ..) (NormedSpace.sphere_nonempty.mpr zero_le_one),
    hφ.one_menu_exact⟩


theorem sextic_one_positive {η : ℝ} (hη : 0 < η) :
    0 < W_M (sextic η) (Metric.sphere (0:ℂ) 1) 1 := by
  rw [(sextic_menu_values hη).2]
  positivity

/-- Arbitrary norms use both the rescaled unit sphere and its own metric,
not an unproved comparison of norms with a fixed test sphere. -/
theorem sextic_norm_sphere (N : RealNorm ℂ) {η : ℝ} (hη : 0 < η) :
    0 < W_M (WithNorm.ofX N ∘ sextic η) (Metric.sphere (0:WithNorm N) 1) 1 := by
  obtain ⟨φ,h⟩ := six_exists hη
  obtain ⟨hthreshold,hshort⟩ := (euclidean_criterion h.data).mp (sextic_one_positive hη)
  exact (angular_criterion h.data N).1.mpr ⟨rfl,hthreshold.2,hshort⟩

theorem sextic_recovery_limit :
    Tendsto (fun η : ℝ => W_M (sextic η) (Metric.sphere (0:ℂ) 1) 1)
      (𝓝[>] 0) (𝓝 1) := by
  have pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  let g := fun η : ℝ => Real.sqrt ((1+10*Real.sqrt 5/Real.sqrt (500+η^2))/2)
  have hc : ContinuousAt g 0 := by dsimp [g]; fun_prop (disch := positivity)
  have hk : Real.sqrt 500 = 10*Real.sqrt 5 := by
    have h5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have h500 := Real.sq_sqrt (show (0:ℝ) ≤ 500 by norm_num)
    nlinarith only [h5,h500,Real.sqrt_nonneg 5,Real.sqrt_nonneg 500]
  have h0 : g 0 = 1 := by
    simp [g,hk]
    norm_num
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [pos] with η hη
  exact (sextic_menu_values hη).2.symm

#print axioms SixLift.actual_long_outputs
#print axioms SixLift.two_menu_exact
#print axioms SixLift.all_outputs_dominated
#print axioms SixLift.one_menu_exact
#print axioms sextic_menu_values
#print axioms sextic_norm_sphere
#print axioms sextic_recovery_limit
end
end StructureCompetition.Angular
