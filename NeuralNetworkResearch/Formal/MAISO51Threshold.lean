import MAISO51Phase
import MAISO51Attainment
import MAISO51PureLocal

/-! # The O51 global phase value and threshold maximum -/

open Set Filter
open scoped Topology
open MAIS.PhaseSymmetry MAIS.O51Global MAIS.O51Moments MAIS.O51Candidates
open MAIS.O51Phase MAIS.O51Attainment
open MAIS.O51PureLocal MAIS.O51LocalBoundary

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

private theorem clipped_complement (t : ℝ) : max 0 (1 - t) = 1 - min t 1 := by
  by_cases ht : t ≤ 1
  · rw [min_eq_left ht, max_eq_right (sub_nonneg.mpr ht)]
  · have ht' := (lt_of_not_ge ht).le
    rw [min_eq_right ht', max_eq_left (sub_nonpos.mpr ht'), sub_self]

/-- The clipped conditional variance bound gives the ceiling in (2), with
strict separation for every mixed network at or above the ceiling. -/
private theorem energy_comparison_of_baseline_le_penalty {S I p : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hp : baseline S I ≤ p) (x : Network) :
    baseline S I ≤ energy S I p x ∧
      (¬Pure x → baseline S I < energy S I p x) := by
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
  have hv' : 0 < variance S := by
    unfold variance
    exact div_pos (mul_pos (sub_pos.mpr hS') (by linarith)) (by norm_num)
  have hB : 0 < baseline S I := mul_pos (lt_min zero_lt_one hI) hv'
  have hB₁ : baseline S I ≤ variance S := by
    simpa [baseline] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
  have hB₂ : baseline S I ≤ I * variance S :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hv
  have h₁ := rowRisk_ge_clipped_variance hS.le hS'.le ha (x.1 * x.2.1) x.2.2.1
  have h₂ := rowRisk_ge_clipped_variance hS.le hS'.le hd (x.1 * x.2.1) x.2.2.2
  rw [clipped_complement] at h₁ h₂
  have hprod : networkInterference x = 2 * a * d := by
    unfold networkInterference a d
    ring
  have hpen : baseline S I * (2 * a * d) ≤ p * (2 * a * d) :=
    mul_le_mul_of_nonneg_right hp (mul_nonneg (mul_nonneg (by norm_num) ha) hd)
  have hcross : baseline S I * (2 * (A * D)) ≤ baseline S I * (2 * a * d) :=
    mul_le_mul_of_nonneg_left (by linarith [hAD]) hB.le
  have hgeometry : 1 ≤ (1 - A) ^ 2 + (1 - D) ^ 2 + 2 * (A * D) := by
    nlinarith [sq_nonneg (A + D - 1)]
  have hgain := mul_le_mul_of_nonneg_left hgeometry hB.le
  have hr₁ := (mul_le_mul_of_nonneg_right hB₁ (sq_nonneg (1 - A))).trans h₁
  have hr₂ := (mul_le_mul_of_nonneg_right hB₂ (sq_nonneg (1 - D))).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hI.le)
  rw [← penalized_eq_energy, show penalized (energy S I 0) networkInterference p x =
      energy S I 0 x + p * networkInterference x from rfl, hprod]
  simp only [energy, objective, zero_mul, mul_zero, add_zero]
  constructor
  · nlinarith only [hgain, hr₁, hr₂, hcross, hpen]
  · intro hm
    have hw₁ : x.1 ≠ 0 := fun hz => hm (Or.inl hz)
    have hw₂ : x.2.1 ≠ 0 := fun hz => hm (Or.inr hz)
    by_cases ha' : a < 1
    · have hx' := rowRisk_gt_clipped_variance hS hS' ha ha'
        (mul_ne_zero hw₁ hw₂) x.2.2.1
      have hfirst : baseline S I * (1 - A) ^ 2 <
          rowRisk S a (x.1 * x.2.1) x.2.2.1 :=
        (mul_le_mul_of_nonneg_right hB₁ (sq_nonneg (1 - A))).trans_lt
          (by simpa [A, min_eq_left ha'.le] using hx')
      nlinarith only [hgain, hfirst, hr₂, hcross, hpen]
    · have hA : A = 1 := min_eq_right (le_of_not_gt ha')
      have hD' : 0 < D := lt_min (sq_pos_of_ne_zero hw₂) zero_lt_one
      have hg : 1 < (1 - A) ^ 2 + (1 - D) ^ 2 + 2 * (A * D) := by
        rw [hA]
        nlinarith only [sq_pos_of_pos hD']
      have hsg := mul_lt_mul_of_pos_left hg hB
      nlinarith only [hsg, hr₁, hr₂, hcross, hpen]

theorem baseline_le_energy_of_baseline_le_penalty {S I p : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hp : baseline S I ≤ p) (x : Network) :
    baseline S I ≤ energy S I p x :=
  (energy_comparison_of_baseline_le_penalty hS hS' hI hp x).1

theorem baseline_lt_energy_of_mixed_at_ceiling {S I p : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hp : baseline S I ≤ p) (x : Network) (hx : ¬Pure x) :
    baseline S I < energy S I p x :=
  (energy_comparison_of_baseline_le_penalty hS hS' hI hp x).2 hx

private theorem active_row_lower {S a c b : ℝ} (hS : 0 < S) (hS' : S < 1)
    (ha : 0 ≤ a) (hb : -min 0 c ≤ b) :
    variance S * (max 0 (1-a))^2 + variance S * c^2 ≤ rowRisk S a c b := by
  rw [MAIS.O51Sign.rowRisk_of_nonnegative_preactivation hS.le hS'.le ha hb]
  have hv := variance_nonnegative hS hS'
  have hcl : (max 0 (1-a))^2 ≤ (a-1)^2 := by
    rcases le_total 1 a with h | h
    · rw [max_eq_left (sub_nonpos.mpr h)]
      nlinarith only [sq_nonneg (a-1)]
    · rw [max_eq_right (sub_nonneg.mpr h)]
      ring_nf
      rfl
  have hmul := mul_le_mul_of_nonneg_left hcl hv
  nlinarith only [hmul, sq_nonneg (b + (a - 1 + c) * ((1-S)/2))]

/-- When one row stays affine on the feature square, its cross variance
already supplies half the penalty needed in the global ceiling estimate. -/
private theorem energy_ge_baseline_of_active_row {S I : ℝ} (hS : 0 < S)
    (hS' : S < 1) (hI : 0 < I) (x : Network)
    (hx : -min 0 (x.1*x.2.1) ≤ x.2.2.1 ∨ -min 0 (x.1*x.2.1) ≤ x.2.2.2) :
    baseline S I ≤ energy S I (baseline S I / 2) x := by
  let a := x.1^2
  let d := x.2.1^2
  let c := x.1*x.2.1
  let A := min a 1
  let D := min d 1
  let B := baseline S I
  let v := variance S
  have ha : 0 ≤ a := sq_nonneg _
  have hd : 0 ≤ d := sq_nonneg _
  have hAD : A*D ≤ a*d := mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hd zero_le_one) ha
  have hc : c^2 = a*d := by unfold c a d; ring
  have hv : 0 ≤ v := variance_nonnegative hS hS'
  have hB : 0 ≤ B := mul_nonneg (le_min zero_le_one hI.le) hv
  have hBV : B ≤ v := by
    simpa only [B, baseline, one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
  have hBI : B ≤ I*v := mul_le_mul_of_nonneg_right (min_le_right _ _) hv
  have h1 := rowRisk_ge_clipped_variance hS.le hS'.le ha c x.2.2.1
  have h2 := mul_le_mul_of_nonneg_left
    (rowRisk_ge_clipped_variance hS.le hS'.le hd c x.2.2.2) hI.le
  rw [clipped_complement] at h1 h2
  have h1' := mul_le_mul_of_nonneg_right hBV (sq_nonneg (1-A))
  have h2' := mul_le_mul_of_nonneg_right hBI (sq_nonneg (1-D))
  have hgeometry : 1 ≤ (1-A)^2 + (1-D)^2 + 2*c^2 := by
    rw [hc]
    nlinarith only [hAD, sq_nonneg (A+D-1)]
  have hgain := mul_le_mul_of_nonneg_left hgeometry hB
  rw [← penalized_eq_energy]
  change B ≤ energy S I 0 x + (B/2) * networkInterference x
  simp only [energy, objective, networkInterference, zero_mul, mul_zero, add_zero]
  change B ≤ rowRisk S a c x.2.2.1 + I*rowRisk S d c x.2.2.2 + (B/2)*(2*c^2)
  rcases hx with hx | hx
  · have hactive := active_row_lower hS hS' ha hx
    rw [clipped_complement] at hactive
    have hm := mul_le_mul_of_nonneg_right hBV (sq_nonneg c)
    nlinarith only [hgain, hactive, h2, h1', h2', hm]
  · have hactive := mul_le_mul_of_nonneg_left (active_row_lower hS hS' hd hx) hI.le
    rw [clipped_complement] at hactive
    have hm := mul_le_mul_of_nonneg_right hBI (sq_nonneg c)
    nlinarith only [hgain, hactive, h1, h1', h2', hm]

private theorem pure_tie_active_row {S I p : ℝ} (hS : 0 < S)
    (hS' : S < 1) (hI : 0 < I) (x : Network) (hx : Pure x)
    (he : energy S I p x = baseline S I) :
    -min 0 (x.1*x.2.1) < x.2.2.1 ∨ -min 0 (x.1*x.2.1) < x.2.2.2 := by
  rcases x with ⟨w₁,w₂,b₁,b₂⟩
  change w₁ = 0 ∨ w₂ = 0 at hx
  have hv := variance_nonnegative hS hS'
  have hBV : baseline S I ≤ variance S := by
    simpa only [baseline, one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) I) hv
  have hBI : baseline S I ≤ I*variance S := mul_le_mul_of_nonneg_right (min_le_right _ _) hv
  have hmean : 0 < (1-S)/2 := by linarith
  rcases hx with rfl | rfl
  · simp only [energy, objective, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero,
      dropped_row_risk hS.le hS'.le] at he
    have hrow : 0 ≤ rowRisk S (w₂^2) 0 b₂ :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hnonneg := mul_nonneg hI.le hrow
    have hb : 0 < b₁ := by
      by_contra! hn
      rw [relu, max_eq_left hn] at he
      nlinarith only [he, hnonneg, hBV, sq_pos_of_pos hmean]
    exact Or.inl (by simpa using hb)
  · simp only [energy, objective, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      dropped_row_risk hS.le hS'.le] at he
    have hnonneg : 0 ≤ rowRisk S (w₁^2) 0 b₁ :=
      MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
    have hb : 0 < b₂ := by
      by_contra! hn
      rw [relu, max_eq_left hn] at he
      nlinarith only [he, hnonneg, hBI, mul_pos hI (sq_pos_of_pos hmean)]
    exact Or.inr (by simpa using hb)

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

set_option maxHeartbeats 900000 in
/-- The global cutoff is strictly below the variance ceiling. A pure limit
at the ceiling would stay in an affine-row neighborhood where half the
ceiling already blocks strict improvement. -/
theorem threshold_lt_baseline {S I : ℝ} (hS : 0 < S) (hS' : S < 1)
    (hI : 0 < I) : threshold S I < baseline S I := by
  refine lt_of_le_of_ne (threshold_le_baseline hS hS' hI) ?_
  intro he
  let B := baseline S I
  have hB : 0 < B := by
    unfold B baseline variance
    exact mul_pos (lt_min zero_lt_one hI)
      (div_pos (mul_pos (sub_pos.mpr hS') (by linarith)) (by norm_num))
  obtain ⟨ε, hε, Q, hQ, hBox⟩ := uniform_near_pure_box hS.le hS' hI
  have hnear (p : ℝ) (hp : p ∈ Ioo (B/2) B) :
      ∃ x ∈ Q, penalized (energy S I 0) networkInterference p x < B := by
    have hpos : 0 < p := (half_pos hB).trans hp.1
    have hp' : p < threshold S I := he.symm ▸ hp.2
    obtain ⟨x, hx⟩ := (beats_baseline_iff hS hS' hI hpos).2 hp'
    have hmem : x ∈ Q := hBox p hpos.le (show energy S I p x ≤ B+ε by linarith)
    exact ⟨x, hmem, by rwa [penalized_eq_energy]⟩
  have hbase (x : Network) :
      B ≤ penalized (energy S I 0) networkInterference B x := by
    rw [penalized_eq_energy]
    exact baseline_le_energy_of_baseline_le_penalty hS hS' hI le_rfl x
  have hlocal (x : Network) (hx : Pure x)
      (htie : penalized (energy S I 0) networkInterference B x = B) :
      ∀ᶠ y in 𝓝 x, B ≤ penalized (energy S I 0) networkInterference (B/2) y := by
    rw [penalized_eq_energy] at htie
    let g : Network → ℝ := fun y => -min 0 (y.1*y.2.1)
    have hC : Continuous g := continuous_const.min
      (show Continuous (fun y : Network => y.1*y.2.1) by fun_prop) |>.neg
    have h₁ : IsOpen {y : Network | g y < y.2.2.1} :=
      isOpen_lt hC (by fun_prop)
    have h₂ : IsOpen {y : Network | g y < y.2.2.2} :=
      isOpen_lt hC (by fun_prop)
    rcases pure_tie_active_row hS hS' hI x hx htie with ha | ha
    · filter_upwards [h₁.mem_nhds ha] with y hy
      rw [penalized_eq_energy]
      exact energy_ge_baseline_of_active_row hS hS' hI y (Or.inl hy.le)
    · filter_upwards [h₂.mem_nhds ha] with y hy
      rw [penalized_eq_energy]
      exact energy_ge_baseline_of_active_row hS hS' hI y (Or.inr hy.le)
  obtain ⟨x, _, hx, htie⟩ := exists_mixed_threshold_tie_of_locally_ge hQ.isSeqCompact
    (continuous_energy_fixed hS.le hS'.le I 0) continuous_networkInterference
    interference_nonneg (half_lt_self hB) hbase hnear hlocal
  rw [penalized_eq_energy] at htie
  exact (baseline_lt_energy_of_mixed_at_ceiling hS hS' hI le_rfl x hx).ne htie.symm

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

/-- Equation (13) at the unique admissible negative-branch root. -/
def localEndpoint (S I z : ℝ) : ℝ :=
  (baseline S I - max 1 I * negativeBranch S z)/2

private def swapRows (x : Network) : Network := (x.2.1,x.1,x.2.2.2,x.2.2.1)

private theorem swapRows_involutive : Function.Involutive swapRows := by
  rintro ⟨w₁,w₂,b₁,b₂⟩
  rfl

private theorem energy_eq_weighted (S I p : ℝ) (x : Network) :
    energy S I p x = weightedEnergy S 1 I p x := by
  simp only [energy, objective, weightedEnergy, one_mul]

private theorem energy_eq_swapped_weighted (S I p : ℝ) (x : Network) :
    energy S I p x = weightedEnergy S I 1 p (swapRows x) := by
  simp only [energy, objective, weightedEnergy, swapRows, one_mul]
  rw [mul_comm x.2.1 x.1]
  ring

/-- The local endpoint is a lower bound on the global transition, using an
explicit negative-cross perturbation of the more important pure axis. -/
theorem localEndpoint_le_threshold {S I z : ℝ} (hS : 0 < S)
    (hS' : S < 1) (hI : 0 < I) :
    localEndpoint S I z ≤ threshold S I := by
  by_contra! h
  let p := (localEndpoint S I z + threshold S I)/2
  have hp₁ : threshold S I < p := by unfold p; linarith only [h]
  have hp₂ : p < localEndpoint S I z := by unfold p; linarith only [h]
  have hb := beatingPenalties_bddAbove hS hS' hI
  have hp : 0 < p := (show 0 ≤ threshold S I from le_csSup hb (Set.mem_insert _ _)).trans_lt hp₁
  apply hp₁.not_gt
  apply (beats_baseline_iff hS hS' hI hp).1
  rcases le_total I 1 with hI' | hI'
  · have hsmall : p < (I*variance S-1*negativeBranch S z)/2 := by
      simpa only [localEndpoint, baseline, min_eq_right hI', max_eq_left hI'] using hp₂
    obtain ⟨x, hx⟩ := exists_weightedEnergy_lt_of_lt_endpoint hS.le hS' zero_lt_one hsmall
    exact ⟨x, by simpa only [energy_eq_weighted, baseline, min_eq_right hI'] using hx⟩
  · have hsmall : p < (1*variance S-I*negativeBranch S z)/2 := by
      simpa only [localEndpoint, baseline, min_eq_left hI', max_eq_right hI'] using hp₂
    obtain ⟨x, hx⟩ := exists_weightedEnergy_lt_of_lt_endpoint hS.le hS' hI hsmall
    refine ⟨swapRows x, ?_⟩
    simpa only [energy_eq_swapped_weighted, swapRows_involutive x, baseline, min_eq_left hI'] using hx

set_option maxHeartbeats 1100000 in
/-- Every pure tie is locally strict above the directional endpoint. The
equality in the pure risk bound selects the retained feature, including the
equal-importance case. -/
theorem pure_tie_locally_gt {S I z p t : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hz : z ∈ Ioo 0 (mean S)) (hroot : stationary S z = 0)
    (hp : localEndpoint S I z < p) (x : Network) (hx : Pure x)
    (hTie : energy S I t x = baseline S I) :
    ∀ᶠ y in 𝓝 x, y ≠ x → baseline S I < energy S I p y := by
  have hv : 0 < variance S := by
    unfold variance
    exact div_pos (mul_pos (sub_pos.mpr hS') (by linarith)) (by norm_num)
  rcases hx with hw₁ | hw₂
  · have hw : (swapRows x).2.1 = 0 := hw₁
    have hweighted : weightedEnergy S I 1 t (swapRows x) = baseline S I :=
      (energy_eq_swapped_weighted S I t x).symm.trans hTie
    have hbound := first_axis_baseline_le (penalty := t) hS.le hS'.le hI.le zero_le_one hw
    rw [hweighted] at hbound
    have hI' : 1 ≤ I := by
      by_contra! hsmall
      rw [baseline, min_eq_right hsmall.le] at hbound
      exact (mul_lt_mul_of_pos_right hsmall hv).not_ge hbound
    rw [baseline, min_eq_left hI'] at hweighted
    have hpen : (1*variance S-I*negativeBranch S z)/2 < p := by
      simpa only [localEndpoint, baseline, min_eq_left hI', max_eq_right hI'] using hp
    obtain ⟨ha, hb₁, hb₂⟩ := first_axis_eq_of_tie hS.le hS' hI zero_lt_one hw hweighted
    have hloc := first_axis_locally_gt hS hS' hz hroot hI zero_lt_one hpen ha hw hb₁ hb₂
    have hcont : Continuous swapRows := by unfold swapRows; fun_prop
    filter_upwards [(hcont.continuousAt (x := x)).eventually hloc] with y hy
    intro hne
    rw [energy_eq_swapped_weighted, baseline, min_eq_left hI']
    exact hy (fun h => hne (swapRows_involutive.injective h))
  · have hweighted : weightedEnergy S 1 I t x = baseline S I :=
      (energy_eq_weighted S I t x).symm.trans hTie
    have hbound := first_axis_baseline_le (penalty := t) hS.le hS'.le zero_le_one hI.le hw₂
    rw [hweighted] at hbound
    have hI' : I ≤ 1 := by
      by_contra! hlarge
      rw [baseline, min_eq_left hlarge.le] at hbound
      exact (mul_lt_mul_of_pos_right hlarge hv).not_ge hbound
    rw [baseline, min_eq_right hI'] at hweighted
    have hpen : (I*variance S-1*negativeBranch S z)/2 < p := by
      simpa only [localEndpoint, baseline, min_eq_right hI', max_eq_left hI'] using hp
    obtain ⟨ha, hb₁, hb₂⟩ := first_axis_eq_of_tie hS.le hS' zero_lt_one hI hw₂ hweighted
    have hloc := first_axis_locally_gt hS hS' hz hroot zero_lt_one hI hpen ha hw₂ hb₁ hb₂
    simpa only [baseline, min_eq_right hI', energy_eq_weighted] using hloc

/-- The global cutoff is the greatest of zero, the explicit pure endpoint,
and the guarded stationary cutoff values. The only root hypothesis
selects the unique quadratic root in the interval specified by the paper. -/
theorem threshold_isGreatest_with_localEndpoint {S I z : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hz : z ∈ Ioo 0 (mean S)) (hroot : stationary S z = 0) :
    IsGreatest (insert 0 (insert (localEndpoint S I z) (cutoffCandidates S I))) (threshold S I) := by
  apply threshold_isGreatest hS hS' hI (localEndpoint_le_threshold hS hS' hI)
  intro p hp x hx hTie
  exact pure_tie_locally_gt hS hS' hI hz hroot hp x hx hTie

/-- The explicit endpoint root exists uniquely and gives the maximum formula
for every physical pair of parameters in the paper's interior regime. -/
theorem threshold_formula {S I : ℝ} (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) :
    ∃! z, z ∈ Ioo 0 (mean S) ∧ stationary S z = 0 ∧
      IsGreatest (insert 0 (insert (localEndpoint S I z) (cutoffCandidates S I))) (threshold S I) := by
  obtain ⟨z, hz, hr⟩ := stationary_exists S hS hS'
  refine ⟨z, ⟨hz, hr, threshold_isGreatest_with_localEndpoint hS hS' hI hz hr⟩, ?_⟩
  rintro y ⟨hy, hs, _⟩
  by_contra hne
  exact (negativeBranch_strict_min hS hS' hz hr hne).not_ge
    (negativeBranch_strict_min hS hS' hy hs (fun h => hne h.symm)).le

end

#print axioms MAIS.O51Threshold.phase_value_attained
#print axioms MAIS.O51Threshold.threshold_le_baseline
#print axioms MAIS.O51Threshold.baseline_lt_energy_of_mixed_at_ceiling
#print axioms MAIS.O51Threshold.threshold_lt_baseline
#print axioms MAIS.O51Threshold.global_mixed_below_threshold
#print axioms MAIS.O51Threshold.global_pure_above_threshold
#print axioms MAIS.O51Threshold.threshold_left_secants
#print axioms MAIS.O51Threshold.threshold_root_iff_mixed_tie
#print axioms MAIS.O51Threshold.threshold_isGreatest
#print axioms MAIS.O51Threshold.threshold_isGreatest_with_localEndpoint
#print axioms MAIS.O51Threshold.threshold_formula

end MAIS.O51Threshold
