import MAISDecayQuotient

/-! Transfer from maximizing directions to actual open basins, without
requiring a uniform Taylor expansion at the zero trajectory. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology

variable {G ι : Type*} [Group G] [Fintype G] [Nontrivial G] [Fintype ι] [Nonempty ι]

open private MAIS.Decay.continuous_networkCorrelation MAIS.Decay.isCompact_weightUnitSphere
  MAIS.Decay.normalized_weights from MAISDecayObjective

def corr (y : Weights ι G) := networkCorrelation y.1 y.2.1 y.2.2

private theorem gap_outside {P : Weights ι G → Prop}
    (hP : ∀ z, sizeSq z = 1 → corr z = decayThreshold G → ∀ᶠ y in 𝓝 z, P y) :
    ∃ L : ℝ, 0 ≤ L ∧ L < decayThreshold G ∧ ∀ z, sizeSq z = 1 → L < corr z → P z := by
  let K := {z : Weights ι G | sizeSq z = 1} ∩ (interior {y | P y})ᶜ
  have hK : IsCompact K := (show IsCompact {z : Weights ι G | sizeSq z = 1} from
    MAIS.Decay.isCompact_weightUnitSphere).inter_right isOpen_interior.isClosed_compl
  have hpos : 0 < decayThreshold G := decayThreshold_pos
  by_cases hne : K.Nonempty
  · have hc : Continuous (corr (ι:=ι) (G:=G)) := MAIS.Decay.continuous_networkCorrelation
    obtain ⟨z,hz,hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
    have hu : corr z < decayThreshold G := by
      apply lt_of_le_of_ne ((decayThreshold_network_sphere (G:=G) (ι:=ι)).2
        ⟨z.1,z.2.1,z.2.2,hz.1,rfl⟩)
      exact fun he => hz.2 (mem_interior_iff_mem_nhds.mpr (hP z hz.1 he))
    refine ⟨max 0 (corr z),le_max_left _ _,max_lt hpos hu,fun y hy hl => ?_⟩
    by_contra hn
    have hmem : y ∈ K := ⟨hy,fun h => hn (interior_subset h)⟩
    exact hl.not_ge ((hm hmem).trans (le_max_right _ _))
  · refine ⟨0,le_rfl,hpos,fun y hy _ => ?_⟩
    by_contra hn
    exact hne ⟨y,hy,fun h => hn (interior_subset h)⟩

omit [Nonempty ι] [Nontrivial G] in
private theorem lower_sublevel_iff {L : ℝ} {z : Weights ι G} (hz : 0 < sizeSq z) :
    normalizedCE z < -L ↔ energy L z < Real.log (Fintype.card G) := by
  rw [show normalizedCE z = (energy L z - Real.log (Fintype.card G)) / sizeSq z - L by
    have hs : energy L z = energy 0 z + L * sizeSq z := by simp [energy,decayObjective,sizeSq]
    unfold normalizedCE;rw [hs]; field_simp;ring]
  rw [sub_lt_iff_lt_add,neg_add_cancel,div_lt_iff₀ hz,zero_mul,sub_lt_zero]

/-- A scale-invariant property valid on a neighborhood of every maximizer
already holds on a nonempty open set of initial conditions and along *every*
complete trajectory starting there. The open set works for all rates ≥ Λ. -/
theorem near_sharp_chamber {P : Weights ι G → Prop}
    (hP : ∀ z, sizeSq z = 1 → corr z = decayThreshold G → ∀ᶠ y in 𝓝 z, P y)
    (hs : ∀ z : Weights ι G, ∀ s : ℝ, 0 < s → P (s • z) → P z) :
    ∃ U : Set (Weights ι G), IsOpen U ∧ U.Nonempty ∧ Disjoint U (inactive ι G) ∧
      (∀ z ∈ U, P z) ∧
      ∀ r ≥ decayThreshold G, ∀ x v, IsClarkeFlow r x v → x 0 ∈ U →
        ∀ t : ℝ, 0 ≤ t → P (x t) := by
  obtain ⟨L,hL,hLt,hgap⟩ := gap_outside hP
  let U := {z : Weights ι G | energy L z < Real.log (Fintype.card G)}
  have hne : U.Nonempty := by
    have h := mt (decayObjective_exact_threshold (G:=G) (ι:=ι) L).mp hLt.not_ge
    push Not at h
    obtain ⟨u,v,w,h⟩ := h
    rw [decayObjective_zero] at h
    exact ⟨(u,v,w),h⟩
  have hp (z) (hz : z ∈ U) : L * sizeSq z < corr z := by
    have hh := log_card_sub_correlation_le_networkCrossEntropy z.1 z.2.1 z.2.2
    change energy L z < _ at hz
    unfold energy decayObjective at hz
    unfold sizeSq corr
    linarith only [hz, hh]
  have hpos (z) (hz : z ∈ U) : 0 < sizeSq z := by
    apply networkSqNorm_pos_of_weights_ne_zero
    by_contra! h
    have he : z = 0 := Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    subst z
    exact (lt_irrefl _ ((show energy L (0:Weights ι G) < _ from hz).trans_eq
      (decayObjective_zero (G:=G) (ι:=ι) L).symm))
  have hall (z) (hz : z ∈ U) : P z := by
    have hh := hpos z hz
    let a := (Real.sqrt (sizeSq z))⁻¹
    obtain ⟨hn,he⟩ := MAIS.Decay.normalized_weights z.1 z.2.1 z.2.2 hh
    apply hs z a (inv_pos.mpr (Real.sqrt_pos.mpr hh))
    exact hgap _ hn (((lt_div_iff₀ hh).mpr (hp z hz)).trans_eq he.symm)
  refine ⟨U,isOpen_lt (energy_charts L).cont continuous_const,hne,
    Set.disjoint_left.mpr ?_,hall,fun r hr x v h h0 t ht => hall _ ?_⟩
  · intro z hz hy
    have he : corr z = 0 := by
      unfold corr
      rw [network_correlation_eq_centered_logits]
      simp [center,mean,inactive_logits hy]
    exact (hp z hz).not_ge (he.trans_le (mul_nonneg hL (sizeSq_nonneg z)))
  · have hh := hpos _ h0
    exact (lower_sublevel_iff (h.no_hit hh t ht)).mp
      ((h.normalized_bound hh hr t ht).trans_lt ((lower_sublevel_iff hh).mpr h0))

#print axioms near_sharp_chamber
end
end MAIS.Decay
