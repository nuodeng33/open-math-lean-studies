import MAISO51Phase
import MAISO51Attainment

/-! # The O51 global phase value and threshold maximum -/

open Set Filter
open scoped Topology
open MAIS.PhaseSymmetry MAIS.O51Global MAIS.O51Moments MAIS.O51Candidates
open MAIS.O51Phase MAIS.O51Attainment

namespace MAIS.O51Threshold

noncomputable section

def networkInterference (p : Network) : ℝ := 2 * (p.1 * p.2.1) ^ 2

def Pure (p : Network) : Prop := p.1 = 0 ∨ p.2.1 = 0

def baseline (S I : ℝ) : ℝ := min 1 I * variance S

def constantLoss (S I : ℝ) : ℝ := (1 + I) * ((1 - S) / 3)

def threshold (S I : ℝ) : ℝ :=
  sSup (beatingPenalties (energy S I 0) networkInterference (baseline S I))

theorem penalized_eq_energy (S I p : ℝ) (x : Network) :
    penalized (energy S I 0) networkInterference p x = energy S I p x := by
  unfold penalized energy networkInterference objective
  ring

theorem interference_nonneg (x : Network) : 0 ≤ networkInterference x := by
  unfold networkInterference
  positivity

private theorem continuous_networkInterference : Continuous networkInterference := by
  unfold networkInterference
  fun_prop

private theorem continuous_energy_fixed {S : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) (I p : ℝ) :
    Continuous (energy S I p) := by
  have hmap : Continuous (fun x : Network => (p, x)) :=
    continuous_const.prodMk continuous_id
  have hC := (energy_continuous hS hS' I).comp hmap
  exact hC

theorem interference_pos_of_mixed {x : Network} (hx : ¬Pure x) :
    0 < networkInterference x := by
  unfold networkInterference
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero
    (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))))

private theorem variance_nonnegative {S : ℝ} (hS : 0 < S) (hS' : S < 1) :
    0 ≤ variance S := by
  unfold variance
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hS'.le) (by linarith)) (by norm_num)

/-- The clipped conditional variance bound gives the physical ceiling in (2). -/
theorem baseline_le_energy_of_baseline_le_penalty {S I p : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hp : baseline S I ≤ p) (x : Network) :
    baseline S I ≤ energy S I p x := by
  let a := x.1 ^ 2
  let d := x.2.1 ^ 2
  let A := min a 1
  let D := min d 1
  have ha : 0 ≤ a := sq_nonneg _
  have hd : 0 ≤ d := sq_nonneg _
  have hD : 0 ≤ D := le_min hd zero_le_one
  have hAD : A * D ≤ a * d :=
    mul_le_mul (min_le_left _ _) (min_le_left _ _) hD ha
  have hv := variance_nonnegative hS hS'
  have hB : 0 ≤ baseline S I := mul_nonneg (le_min zero_le_one hI.le) hv
  have hB₁ : baseline S I ≤ variance S := by
    simpa [baseline] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
  have hB₂ : baseline S I ≤ I * variance S :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hv
  have hclip (t : ℝ) : max 0 (1 - t) = 1 - min t 1 := by
    by_cases ht : t ≤ 1
    · rw [min_eq_left ht, max_eq_right (sub_nonneg.mpr ht)]
    · have ht' := (lt_of_not_ge ht).le
      rw [min_eq_right ht', max_eq_left (sub_nonpos.mpr ht'), sub_self]
  have h₁ := rowRisk_ge_clipped_variance hS.le hS'.le ha (x.1 * x.2.1) x.2.2.1
  have h₂ := rowRisk_ge_clipped_variance hS.le hS'.le hd (x.1 * x.2.1) x.2.2.2
  rw [hclip] at h₁ h₂
  have hprod : networkInterference x = 2 * a * d := by
    unfold networkInterference a d
    ring
  have hpen : baseline S I * (2 * a * d) ≤ p * (2 * a * d) :=
    mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg (by norm_num) ha) hd)
  have hcross : baseline S I * (2 * (A * D)) ≤ baseline S I * (2 * a * d) :=
    mul_le_mul_of_nonneg_left (by linarith [hAD]) hB
  have hgeometry : 1 ≤ (1 - A) ^ 2 + (1 - D) ^ 2 + 2 * (A * D) := by
    nlinarith [sq_nonneg (A + D - 1)]
  have hgain := mul_le_mul_of_nonneg_left hgeometry hB
  have hr₁ := (mul_le_mul_of_nonneg_right hB₁ (sq_nonneg (1 - A))).trans h₁
  have hr₂ := (mul_le_mul_of_nonneg_right hB₂ (sq_nonneg (1 - D))).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hI.le)
  rw [← penalized_eq_energy, show penalized (energy S I 0) networkInterference p x =
      energy S I 0 x + p * networkInterference x from rfl, hprod]
  simp only [energy, objective, zero_mul, mul_zero, add_zero]
  change baseline S I ≤ rowRisk S a (x.1 * x.2.1) x.2.2.1 +
    I * rowRisk S d (x.1 * x.2.1) x.2.2.2 + p * (2 * a * d)
  nlinarith only [hgain, hr₁, hr₂, hcross, hpen]

private theorem baseline_upperBounds_beatingPenalties {S I : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) :
    baseline S I ∈ upperBounds
      (beatingPenalties (energy S I 0) networkInterference (baseline S I)) := by
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | ⟨_, x, hx⟩
  · exact mul_nonneg (le_min zero_le_one hI.le) (variance_nonnegative hS hS')
  · by_contra! h
    rw [penalized_eq_energy] at hx
    exact (not_lt_of_ge (baseline_le_energy_of_baseline_le_penalty hS hS' hI h.le x)) hx

theorem beatingPenalties_bddAbove {S I : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) :
    BddAbove (beatingPenalties (energy S I 0) networkInterference (baseline S I)) :=
  ⟨baseline S I, baseline_upperBounds_beatingPenalties hS hS' hI⟩

theorem threshold_le_baseline {S I : ℝ} (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) :
    threshold S I ≤ baseline S I :=
  csSup_le ⟨0, Set.mem_insert _ _⟩ (baseline_upperBounds_beatingPenalties hS hS' hI)

theorem beats_baseline_iff {S I p : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hI : 0 < I) (hp : 0 < p) :
    (∃ x, energy S I p x < baseline S I) ↔ p < threshold S I := by
  simpa only [threshold, penalized_eq_energy] using
    beats_pure_iff_lt_sup interference_nonneg (beatingPenalties_bddAbove hS hS' hI) hp

theorem baseline_le_energy_of_threshold_le {S I p : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hI : 0 < I) (hp : 0 < p) (hlimit : threshold S I ≤ p) (x : Network) :
    baseline S I ≤ energy S I p x := by
  by_contra! hx
  exact hlimit.not_gt ((beats_baseline_iff hS hS' hI hp).1 ⟨x, hx⟩)

/-- Every global optimizer below the positive cutoff is mixed. -/
theorem global_mixed_below_threshold {S I p : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hI : 0 < I) (hp : 0 < p) (hlimit : p < threshold S I)
    {x : Network} (hmin : ∀ y, energy S I p x ≤ energy S I p y) : ¬Pure x := by
  intro hx
  obtain ⟨y, hy⟩ := (beats_baseline_iff hS hS' hI hp).2 hlimit
  have hbase : baseline S I ≤ energy S I p x :=
    lower_bound_pure_objective hS.le hS'.le hI.le p _ _ _ _ hx
  exact (not_lt_of_ge hbase) ((hmin y).trans_lt hy)

/-- Every global optimizer strictly above the cutoff is pure. -/
theorem global_pure_above_threshold {S I p : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hI : 0 < I) (hp : 0 < p) (hlimit : threshold S I < p)
    {x : Network} (hmin : ∀ y, energy S I p x ≤ energy S I p y) : Pure x := by
  by_contra hx
  obtain ⟨y, _, hy⟩ := pure_energy_exists (penalty := p) (I := I) hS.le hS'.le
  have he : energy S I p x = baseline S I :=
    le_antisymm ((hmin y).trans_eq hy)
      (baseline_le_energy_of_threshold_le hS hS' hI hp hlimit.le x)
  have h := positive_interference_tie_le_sup interference_nonneg
    (beatingPenalties_bddAbove hS hS' hI) hp (interference_pos_of_mixed hx)
    (by rwa [penalized_eq_energy])
  exact hlimit.not_ge h

set_option maxHeartbeats 1600000 in
/-- The left secants converge to the largest interference among physical
threshold minimizers, including when this maximum is zero. -/
theorem threshold_left_secants {S I : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hI : 0 < I) (hp : 0 < threshold S I) :
    ∃ y : Network, energy S I (threshold S I) y = baseline S I ∧
      (∀ z, energy S I (threshold S I) z = baseline S I →
        networkInterference z ≤ networkInterference y) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ p ∈ Ioo (threshold S I - δ) (threshold S I),
        ∀ x : Network, (∀ z, energy S I p x ≤ energy S I p z) →
        networkInterference y ≤ (baseline S I - energy S I p x) / (threshold S I - p) ∧
          (baseline S I - energy S I p x) / (threshold S I - p) <
            networkInterference y + ε := by
  let t := threshold S I
  obtain ⟨η, hη, Q, hQ, hBox⟩ := uniform_near_pure_box hS.le hS' hI
  have hC := continuous_energy_fixed hS.le hS'.le I
  let tie : Set Network := {x | energy S I t x = baseline S I}
  have hsub : tie ⊆ Q := by
    intro x hx
    apply hBox t hp.le
    change energy S I t x ≤ baseline S I + η
    change energy S I t x = baseline S I at hx
    rw [hx]
    exact le_add_of_nonneg_right hη.le
  have hcomp : IsCompact tie := hQ.of_isClosed_subset
    (isClosed_eq (hC t) continuous_const) hsub
  obtain ⟨x₀, _, hx₀⟩ := pure_energy_exists (penalty := t) (I := I) hS.le hS'.le
  obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn ⟨x₀, hx₀⟩
    continuous_networkInterference.continuousOn
  have hmax' {z : Network} (hz : energy S I t z = baseline S I) :
      networkInterference z ≤ networkInterference y :=
    isMaxOn_iff.mp hmax z hz
  refine ⟨y, hy, fun _ hz => hmax' hz, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := threshold_left_secants_approximate_max_interference
    hQ (hC 0) continuous_networkInterference
    (show penalized (energy S I 0) networkInterference t y = baseline S I by
      rwa [penalized_eq_energy]) (interference_nonneg y)
    (fun z => by
      rw [penalized_eq_energy]
      exact baseline_le_energy_of_threshold_le hS hS' hI hp le_rfl z)
    (fun _ _ hz => hmax' (by simpa only [penalized_eq_energy] using hz)) hε
  refine ⟨min δ t, lt_min hδ hp, ?_⟩
  intro p hpt x hx
  have hpt' : p ∈ Ioo (t - δ) t :=
    ⟨(sub_le_sub_left (min_le_left _ _) _).trans_lt hpt.1, hpt.2⟩
  have hpos : 0 < p := (sub_nonneg.mpr (min_le_right δ t)).trans_lt hpt.1
  obtain ⟨z, _, hz⟩ := pure_energy_exists (penalty := p) (I := I) hS.le hS'.le
  have hq : x ∈ Q := by
    apply hBox p hpos.le
    change energy S I p x ≤ baseline S I + η
    exact ((hx z).trans_eq hz).trans (le_add_of_nonneg_right hη.le)
  simpa only [penalized_eq_energy] using hs p hpt' x hq
    (by simpa only [penalized_eq_energy] using hx y)

/-- The original objective has a minimum, and the polynomial comparison
has exactly its gain as greatest element. -/
theorem phase_value_attained {S I p : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < p) :
    ∃ x : Network,
      (∀ y, energy S I p x ≤ energy S I p y) ∧
      IsGreatest (paperGainCandidates S I p (constantLoss S I - baseline S I))
        (constantLoss S I - energy S I p x) := by
  obtain ⟨w₁, w₂, b₁, b₂, h⟩ := globallyMinimizes_exists hS.le hS' hI hp.le
  refine ⟨(w₁, w₂, b₁, b₂), fun y => h _ _ _ _, ?_⟩
  exact paperGainCandidates_isGreatest_of_global hS hS' hI hp h

def cutoffCandidates (S I : ℝ) : Set ℝ :=
  let K := constantLoss S I - baseline S I
  { p | 0 < p ∧ ∃ (x : MixedChart) (large : Bool) (j l : Fin 4),
      (∀ i, 0 ≤ o51ClippingGuard large j l x i) ∧ 0 < x.1 ∧
      0 < mixedCross S I x ∧
      StationaryRatio
        (fun y => (paperChamberP S I large j l y) ^ 2 - 24 * K * y.1 *
          paperChamberQ S I large j l y)
        (fun y => 1152 * K * y.1 ^ 4) x p }

theorem cutoff_value_le_threshold {S I p : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hp : p ∈ cutoffCandidates S I) :
    p ≤ threshold S I := by
  rcases hp with ⟨hpp, x, large, j, l, hguard, ht, hM, hstat⟩
  obtain ⟨s, hs, htie, _⟩ := cutoff_candidate_realizes_tie hS hS' hI hguard ht hM hstat
  let net : Network := (Real.sqrt s, -x.1 * Real.sqrt s, s * x.2.1, s * x.1 * x.2.2)
  have hsr := Real.sqrt_pos.2 hs
  have hmix : ¬Pure net := by
    intro h
    rcases h with h | h
    · exact hsr.ne' h
    · exact (mul_ne_zero (neg_ne_zero.mpr ht.ne') hsr.ne') h
  have he : penalized (energy S I 0) networkInterference p net = baseline S I := by
    rw [penalized_eq_energy]
    exact htie
  exact positive_interference_tie_le_sup interference_nonneg
    (beatingPenalties_bddAbove hS hS' hI) hpp
    (interference_pos_of_mixed hmix) he

/-- At a positive threshold the mixed stationary root test is equivalent
to physical coexistence with pure storage. -/
theorem threshold_root_iff_mixed_tie {S I : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hp : 0 < threshold S I) :
    threshold S I ∈ cutoffCandidates S I ↔
      ∃ x : Network, ¬Pure x ∧ energy S I (threshold S I) x = baseline S I := by
  constructor
  · rintro ⟨_, x, large, j, l, hg, ht, hM, hstat⟩
    obtain ⟨s, hs, htie, _⟩ := cutoff_candidate_realizes_tie hS hS' hI hg ht hM hstat
    let net : Network := (Real.sqrt s, -x.1 * Real.sqrt s, s * x.2.1, s * x.1 * x.2.2)
    have hsr := Real.sqrt_pos.2 hs
    refine ⟨net, ?_, htie⟩
    rintro (h | h)
    · exact hsr.ne' h
    · exact (mul_ne_zero (neg_ne_zero.mpr ht.ne') hsr.ne') h
  · rintro ⟨x, hx, htie⟩
    have hbase (y : Network) : baseline S I ≤ energy S I (threshold S I) y := by
      by_contra! h
      have he : penalized (energy S I 0) networkInterference (threshold S I) y <
          baseline S I := by rwa [penalized_eq_energy]
      exact (lt_irrefl _) ((beats_pure_iff_lt_sup interference_nonneg
        (beatingPenalties_bddAbove hS hS' hI) hp).1 ⟨y, he⟩)
    have hmin : GloballyMinimizes S I (threshold S I) x.1 x.2.1 x.2.2.1 x.2.2.2 :=
      fun u v h k => htie.trans_le (hbase (u, v, h, k))
    obtain ⟨y, large, j, l, hg, ht, hM, hs⟩ :=
      mixed_global_pure_tie_has_cutoff_candidate hS hS' hI hp
        (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) hmin htie
    exact ⟨hp, y, large, j, l, hg, ht, hM, hs⟩

set_option maxHeartbeats 1600000 in
/-- The global cutoff is the greatest of zero, the local endpoint, and the
stationary cutoff values. The analytic inputs are the lower bound from local
instability and the strict local claim at each
pure tie above the endpoint. Physical compactness is discharged here. -/
theorem threshold_isGreatest {S I endpoint : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hEndpoint : endpoint ≤ threshold S I)
    (hLocal : ∀ lower > endpoint, ∀ x, Pure x →
      energy S I (threshold S I) x = baseline S I →
      ∀ᶠ y in 𝓝 x, y ≠ x → baseline S I < energy S I lower y) :
    IsGreatest (insert 0 (insert endpoint (cutoffCandidates S I))) (threshold S I) := by
  have hb := beatingPenalties_bddAbove hS hS' hI
  have h0 : 0 ≤ threshold S I := le_csSup hb (Set.mem_insert _ _)
  refine ⟨?_, ?_⟩
  · by_cases hz : threshold S I = 0
    · rw [hz]
      exact Set.mem_insert _ _
    · have hp : 0 < threshold S I := lt_of_le_of_ne h0 (Ne.symm hz)
      by_cases he : threshold S I = endpoint
      · rw [he]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · have hB (x : Network) :
            baseline S I ≤ penalized (energy S I 0) networkInterference (threshold S I) x := by
          by_contra! h
          exact (lt_irrefl _) ((beats_pure_iff_lt_sup interference_nonneg hb hp).1 ⟨x, h⟩)
        have hP (p : ℝ) (x : Network) (hx : Pure x) :
            baseline S I ≤ penalized (energy S I 0) networkInterference p x := by
          rw [penalized_eq_energy]
          exact lower_bound_pure_objective hS.le hS'.le hI.le p _ _ _ _ hx
        obtain ⟨ε, hε, Q, hQ, hBox⟩ := uniform_near_pure_box hS.le hS' hI
        have hQ' (lower : ℝ) (hl : lower ∈ Ioo 0 (threshold S I)) :
            ∃ R : Set Network, IsSeqCompact R ∧ ∀ p ∈ Ioo lower (threshold S I),
              ∃ x ∈ R, penalized (energy S I 0) networkInterference p x < baseline S I := by
          refine ⟨Q, hQ.isSeqCompact, ?_⟩
          intro p hp'
          have hpos := hl.1.trans hp'.1
          obtain ⟨x, hx⟩ := (beats_pure_iff_lt_sup interference_nonneg hb hpos).2 hp'.2
          refine ⟨x, hBox p hpos.le ?_, hx⟩
          rw [penalized_eq_energy] at hx
          change energy S I p x ≤ baseline S I + ε
          linarith
        have hC := continuous_energy_fixed hS.le hS'.le I 0
        rcases threshold_eq_endpoint_or_mixed_tie hC continuous_networkInterference
          interference_nonneg hp hEndpoint hB hP hQ'
          (fun lower hl x hpx hxt => by
            simp only [penalized_eq_energy] at hxt ⊢
            exact hLocal lower hl x hpx hxt) with h | ⟨x, hpx, hxt⟩
        · exact False.elim (he h)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            ((threshold_root_iff_mixed_tie hS hS' hI hp).2
              ⟨x, hpx, by simpa only [penalized_eq_energy] using hxt⟩))
  · intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · exact h0
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact hEndpoint
    · exact cutoff_value_le_threshold hS hS' hI h

end

#print axioms MAIS.O51Threshold.phase_value_attained
#print axioms MAIS.O51Threshold.threshold_le_baseline
#print axioms MAIS.O51Threshold.global_mixed_below_threshold
#print axioms MAIS.O51Threshold.global_pure_above_threshold
#print axioms MAIS.O51Threshold.threshold_left_secants
#print axioms MAIS.O51Threshold.threshold_root_iff_mixed_tie
#print axioms MAIS.O51Threshold.threshold_isGreatest

end MAIS.O51Threshold
