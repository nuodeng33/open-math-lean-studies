module

public import MAISO45Kernel
public import MAISO45CyclicCover
public import MAISO45OptimalDictionaries
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# O45: measurability and integrability of the sector kernels

The gain on a closed sector has finitely many continuous formulas. The chosen
sector has measurable fibers. This suffices for both nested integrations,
including the contributions on the axes.
-/

open MeasureTheory Set Filter
open scoped Interval BigOperators

namespace MAIS.O45Integrals

open MAIS.O45 MAIS.O45Kernel MAIS.Planar

noncomputable section

private theorem continuous_leftDot (u : Plane) : Continuous (dot u) := by
  unfold dot
  fun_prop

private theorem continuous_leftCross (u : Plane) : Continuous (cross u) := by
  unfold cross
  fun_prop

private theorem continuous_rightCross (v : Plane) : Continuous (fun h => cross h v) := by
  unfold cross
  fun_prop

/-- The algebraic sector, including both endpoint rays, is Borel measurable. -/
theorem measurableSet_inSector (u v : Plane) : MeasurableSet {h | inSector u v h} := by
  have hleft : MeasurableSet {h | 0 ≤ cross u h} :=
    measurableSet_le measurable_const (continuous_leftCross u).measurable
  have hright : MeasurableSet {h | 0 ≤ cross h v} :=
    measurableSet_le measurable_const (continuous_rightCross v).measurable
  by_cases huv : 0 ≤ cross u v
  · simpa [inSector, huv, Set.ofPred_and] using hleft.inter hright
  · simpa [inSector, huv, Set.ofPred_or] using hleft.union hright

private theorem pairCode_measurable {X : Type*} [MeasurableSpace X]
    (ρ : ℝ) {P R : X → ℝ} (hP : Measurable P) (hR : Measurable R) :
    Measurable (fun x => pairCode ρ (P x) (R x)) := by
  unfold pairCode
  apply Measurable.ite ((measurableSet_le hP measurable_const).inter
    (measurableSet_le hR measurable_const)) measurable_const
  apply Measurable.ite ((measurableSet_le measurable_const hP).inter
    (measurableSet_le (hR.sub (measurable_const.mul hP)) measurable_const))
    (hP.prodMk measurable_const)
  apply Measurable.ite ((measurableSet_le measurable_const hR).inter
    (measurableSet_le (hP.sub (measurable_const.mul hR)) measurable_const))
    (measurable_const.prodMk hR)
  exact ((hP.sub (measurable_const.mul hR)).div_const _).prodMk
    ((hR.sub (measurable_const.mul hP)).div_const _)

theorem twoRayGain_measurable (τ : ℝ) (u v : Plane) : Measurable (twoRayGain τ u v) := by
  have hP := (continuous_leftDot u).measurable.sub_const τ
  have hR := (continuous_leftDot v).measurable.sub_const τ
  have hab := pairCode_measurable (dot u v) hP hR
  have hA := measurable_fst.comp hab
  have hB := measurable_snd.comp hab
  unfold twoRayGain pairGain
  exact (((measurable_const.mul hP).mul hA).add
    ((measurable_const.mul hR).mul hB)).sub
    (((hA.pow_const 2).add ((measurable_const.mul hA).mul hB)).add (hB.pow_const 2))

theorem sectorIntegrand_measurable {ι : Type*} [DecidableEq ι] (τ : ℝ) (D : ι → Plane)
    (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hlocate : MeasurableSet {h | locate h = i}) :
    Measurable (sectorIntegrand τ D next locate i) :=
  Measurable.ite hlocate (twoRayGain_measurable τ (D i) (D (next i))) measurable_const

private theorem sectorIntegrand_bound_on_compact {ι : Type*} [DecidableEq ι] (τ : ℝ)
    (D : ι → Plane) (next : ι → ι) (locate : Plane → ι) (i : ι)
    {K : Set Plane} (hK : IsCompact K) :
    ∃ C ≥ 0, ∀ p ∈ K, ‖sectorIntegrand τ D next locate i p‖ ≤ C := by
  let ρ := dot (D i) (D (next i))
  let P := fun p => dot (D i) p - τ
  let R := fun p => dot (D (next i)) p - τ
  let a := fun p => (P p - ρ * R p) / (1 - ρ ^ 2)
  let b := fun p => (R p - ρ * P p) / (1 - ρ ^ 2)
  let left := fun p => pairGain ρ (P p) (R p) (P p) 0
  let right := fun p => pairGain ρ (P p) (R p) 0 (R p)
  let both := fun p => pairGain ρ (P p) (R p) (a p) (b p)
  have hP : Continuous P := (continuous_leftDot (D i)).sub continuous_const
  have hR : Continuous R := (continuous_leftDot (D (next i))).sub continuous_const
  have ha : Continuous a := (hP.sub (continuous_const.mul hR)).div_const _
  have hb : Continuous b := (hR.sub (continuous_const.mul hP)).div_const _
  have hl : Continuous left := by dsimp only [left, pairGain]; fun_prop
  have hr : Continuous right := by dsimp only [right, pairGain]; fun_prop
  have hh : Continuous both := by dsimp only [both, pairGain]; fun_prop
  let F := fun p => ‖left p‖ + ‖right p‖ + ‖both p‖
  have hF : Continuous F := (hl.norm.add hr.norm).add hh.norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun p hp => ?_⟩
  have hFpos : 0 ≤ F p := by dsimp only [F]; positivity
  have hupper : F p ≤ max 0 C := by
    have h := hC p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hFpos] at h
    exact h.trans (le_max_right _ _)
  apply le_trans _ hupper
  by_cases hcase : locate p = i
  · rw [sectorIntegrand, ite_eq_left hcase]
    change ‖pairGain ρ (P p) (R p) (pairCode ρ (P p) (R p)).1
      (pairCode ρ (P p) (R p)).2‖ ≤ F p
    unfold pairCode
    split_ifs
    · simp [pairGain, hFpos]
    · change ‖left p‖ ≤ F p
      dsimp only [F]
      linarith [norm_nonneg (right p), norm_nonneg (both p)]
    · change ‖right p‖ ≤ F p
      dsimp only [F]
      linarith [norm_nonneg (left p), norm_nonneg (both p)]
    · change ‖both p‖ ≤ F p
      dsimp only [F]
      linarith [norm_nonneg (left p), norm_nonneg (right p)]
  · simpa [sectorIntegrand, hcase] using hFpos

private theorem continuous_halfDensity (s : ℝ) : Continuous (halfDensity s) := by
  unfold halfDensity
  fun_prop

private theorem density_bound (s : ℝ) : ∃ C ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ‖halfDensity s x‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      (continuous_halfDensity s).continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun x hx => (hC x hx).trans (le_max_right _ _)⟩

private theorem intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  exact hC x hx

private theorem pos_mem_symmetric {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ∈ Icc (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩

private theorem neg_mem_symmetric {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -x ∈ Icc (-1 : ℝ) 1 :=
  ⟨neg_le_neg hx.2, (neg_nonpos.mpr hx.1).trans zero_le_one⟩

/-- Borel functions bounded on the coordinate support are integrable in both
continuous parts of the sparse difference operator. -/
theorem differenceIntegrable_of_bound (s : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x‖ ≤ C) : DifferenceIntegrable s f := by
  obtain ⟨B, hB0, hB⟩ := density_bound s
  constructor
  · refine intervalIntegrable_of_bound ((continuous_halfDensity s).measurable.mul hf)
      (C := B * C) fun x hx => ?_
    rw [norm_mul]
    exact mul_le_mul (hB x hx) (hC x (pos_mem_symmetric hx)) (norm_nonneg _) hB0
  · refine intervalIntegrable_of_bound ((continuous_halfDensity s).measurable.mul
      (hf.comp measurable_neg)) (C := B * C) fun x hx => ?_
    rw [norm_mul]
    exact mul_le_mul (hB x hx) (hC (-x) (neg_mem_symmetric hx)) (norm_nonneg _) hB0

private theorem measurable_interval_sections {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (fun x => ∫ y in (0 : ℝ)..1, f (x, y)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- The difference expectation of a jointly Borel integrand is Borel in its
remaining coordinate. -/
theorem measurable_difference_sections (s : ℝ) {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (fun x => differenceExpectation s (fun y => f (x, y))) := by
  have h0 : Measurable (fun x : ℝ => f (x, 0)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  have hp : Measurable (fun h => halfDensity s h.2 * f h) :=
    ((continuous_halfDensity s).measurable.comp measurable_snd).mul hf
  have hn : Measurable (fun h : Plane => halfDensity s h.2 * f (h.1, -h.2)) :=
    ((continuous_halfDensity s).measurable.comp measurable_snd).mul
      (hf.comp (measurable_fst.prodMk measurable_snd.neg))
  exact ((measurable_const.mul h0).add (measurable_interval_sections hp)).add
    (measurable_interval_sections hn)

private theorem norm_differenceExpectation_le (s : ℝ) {f : ℝ → ℝ} {B C : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ y ∈ Icc (0 : ℝ) 1, ‖halfDensity s y‖ ≤ B)
    (hC : ∀ y ∈ Icc (-1 : ℝ) 1, ‖f y‖ ≤ C) :
    ‖differenceExpectation s f‖ ≤ ‖s ^ 2‖ * C + B * C + B * C := by
  have hplus : ‖∫ y in (0 : ℝ)..1, halfDensity s y * f y‖ ≤ B * C := by
    have hg : ∀ y ∈ uIoc (0 : ℝ) 1, ‖halfDensity s y * f y‖ ≤ B * C := by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      rw [norm_mul]
      exact mul_le_mul (hB y hy') (hC y (pos_mem_symmetric hy')) (norm_nonneg _) hB0
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hg
  have hminus : ‖∫ y in (0 : ℝ)..1, halfDensity s y * f (-y)‖ ≤ B * C := by
    have hg : ∀ y ∈ uIoc (0 : ℝ) 1, ‖halfDensity s y * f (-y)‖ ≤ B * C := by
      intro y hy
      rw [uIoc_of_le zero_le_one] at hy
      have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      rw [norm_mul]
      exact mul_le_mul (hB y hy') (hC (-y) (neg_mem_symmetric hy')) (norm_nonneg _) hB0
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hg
  unfold differenceExpectation
  refine (norm_add_le _ _).trans (add_le_add ?_ hminus)
  refine (norm_add_le _ _).trans (add_le_add ?_ hplus)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC 0 (by simp)) (norm_nonneg _)

private theorem differenceIntegrable_nested (s : ℝ) {f : Plane → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖f p‖ ≤ C) :
    DifferenceIntegrable s (fun x => differenceExpectation s (fun y => f (x, y))) := by
  obtain ⟨B, hB0, hB⟩ := density_bound s
  exact differenceIntegrable_of_bound s (measurable_difference_sections s hf)
    (fun x hx => norm_differenceExpectation_le s hB0 hB (fun y hy => hC (x, y) ⟨hx, hy⟩))

/-- The inner and outer kernels are integrable even across clipping boundaries,
as soon as the chosen sector has measurable fibers. -/
theorem sectorIntegrand_nested_integrable {ι : Type*} [DecidableEq ι] (s τ : ℝ)
    (D : ι → Plane) (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hlocate : MeasurableSet {h | locate h = i}) :
    (∀ x, DifferenceIntegrable s (fun y => sectorIntegrand τ D next locate i (x, y))) ∧
    DifferenceIntegrable s (fun x => differenceExpectation s
      (fun y => sectorIntegrand τ D next locate i (x, y))) := by
  let f := sectorIntegrand τ D next locate i
  have hf : Measurable f := sectorIntegrand_measurable τ D next locate i hlocate
  constructor
  · intro x
    obtain ⟨C, _, hC⟩ := sectorIntegrand_bound_on_compact τ D next locate i
      (isCompact_singleton (x := x) |>.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    exact differenceIntegrable_of_bound s (hf.comp (measurable_const.prodMk measurable_id))
      (fun y hy => hC (x, y) ⟨rfl, hy⟩)
  · obtain ⟨C, _, hC⟩ := sectorIntegrand_bound_on_compact τ D next locate i
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_Icc)
    exact differenceIntegrable_nested s hf hC

/-- Population decomposition, with both integration side conditions proved. -/
theorem populationGain_eq_sum_sectorKernel_measurable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s τ : ℝ} {D : ι → Plane} (hτ : 0 < τ) (hD : ∀ i, unit (D i))
    (next : ι → ι) (locate : Plane → ι)
    (distinct : ∀ i, D i ≠ D (next i))
    (adjacent : ∀ i k, outsideSector (D i) (D (next i)) (D k))
    (cover : ∀ h, inSector (D (locate h)) (D (next (locate h))) h)
    (hlocate : ∀ i, MeasurableSet {h | locate h = i}) :
    populationGain s τ D = ∑ i, sectorKernel s τ D next locate i := by
  have hi := fun i => sectorIntegrand_nested_integrable s τ D next locate i (hlocate i)
  exact populationGain_eq_sum_sectorKernel hτ hD next locate distinct adjacent cover
    (fun i => (hi i).1) (fun i => (hi i).2)

theorem inSector_smul_iff {t : ℝ} (ht : 0 < t) (u v h : Plane) :
    inSector u v (t • h) ↔ inSector u v h := by
  have hleft : cross u (t • h) = t * cross u h := by
    change u.1 * (t * h.2) - u.2 * (t * h.1) = _
    unfold cross
    ring
  have hright : cross (t • h) v = t * cross h v := by
    change t * h.1 * v.2 - t * h.2 * v.1 = _
    unfold cross
    ring
  simp only [inSector, hleft, hright, mul_nonneg_iff_of_pos_left ht]

/-- A measurable selector for a finite closed-sector cover. Its first-index
rule is constant along each positive ray, including sector boundary rays. -/
theorem exists_sector_selector_ray_first {ι : Type*} [Fintype ι] [LinearOrder ι]
    (D : ι → Plane) (next : ι → ι)
    (cover : ∀ h, ∃ i, inSector (D i) (D (next i)) h) :
    ∃ locate : Plane → ι,
      (∀ h, inSector (D (locate h)) (D (next (locate h))) h) ∧
      (∀ i, MeasurableSet {h | locate h = i}) ∧
      (∀ (t : ℝ), 0 < t → ∀ h : Plane, locate (t • h) = locate h) ∧
      (∀ h i, locate h = i ↔ inSector (D i) (D (next i)) h ∧
        ∀ j < i, ¬inSector (D j) (D (next j)) h) := by
  classical
  let V (i : ι) : Set Plane := {h | inSector (D i) (D (next i)) h}
  let choices (h : Plane) := Finset.univ.filter (fun i => h ∈ V i)
  have hchoices (h : Plane) : (choices h).Nonempty := by
    obtain ⟨i, hi⟩ := cover h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let locate (h : Plane) := (choices h).min' (hchoices h)
  have hfirst (h : Plane) (i : ι) : locate h = i ↔ h ∈ V i ∧ ∀ j < i, h ∉ V j := by
    constructor
    · intro he
      have hi : i ∈ choices h := he ▸ Finset.min'_mem (choices h) (hchoices h)
      refine ⟨(Finset.mem_filter.mp hi).2, fun j hj hj' => ?_⟩
      have hmem : j ∈ choices h := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩
      have hle : locate h ≤ j := Finset.min'_le _ _ hmem
      exact hj.not_ge (he ▸ hle)
    · rintro ⟨hi, hn⟩
      have hmem : i ∈ choices h := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      apply le_antisymm (Finset.min'_le _ _ hmem)
      by_contra! hlt
      exact hn (locate h) hlt (Finset.mem_filter.mp (Finset.min'_mem _ (hchoices h))).2
  refine ⟨locate, ?_, ?_, ?_, hfirst⟩
  · intro h
    exact (Finset.mem_filter.mp (Finset.min'_mem (choices h) (hchoices h))).2
  · intro i
    have hV (j : ι) : MeasurableSet (V j) := measurableSet_inSector (D j) (D (next j))
    let W (j : ι) : Set Plane := if j < i then (V j)ᶜ else univ
    have hW (j : ι) : MeasurableSet (W j) := by
      dsimp [W]
      split_ifs
      · exact (hV j).compl
      · exact MeasurableSet.univ
    have heq : {h | locate h = i} = V i ∩ ⋂ j, W j := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hfirst]
      refine and_congr_right fun _ => ?_
      constructor
      · intro hn j
        by_cases hj : j < i
        · simpa [W, hj] using hn j hj
        · simp [W, hj]
      · intro hn j hj
        simpa [W, hj] using hn j
    rw [heq]
    exact (hV i).inter (MeasurableSet.iInter hW)
  · intro t ht h
    have he : choices (t • h) = choices h := by
      ext i
      simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact inSector_smul_iff ht (D i) (D (next i)) h
    apply le_antisymm
    · apply Finset.min'_le
      rw [he]
      exact Finset.min'_mem _ (hchoices h)
    · apply Finset.min'_le
      rw [← he]
      exact Finset.min'_mem _ (hchoices (t • h))


theorem exists_sector_selector_ray {ι : Type*} [Fintype ι] [LinearOrder ι]
    (D : ι → Plane) (next : ι → ι)
    (cover : ∀ h, ∃ i, inSector (D i) (D (next i)) h) :
    ∃ locate : Plane → ι,
      (∀ h, inSector (D (locate h)) (D (next (locate h))) h) ∧
      (∀ i, MeasurableSet {h | locate h = i}) ∧
      (∀ (t : ℝ), 0 < t → ∀ h : Plane, locate (t • h) = locate h) := by
  obtain ⟨locate, hcover, hmeas, hray, _⟩ := exists_sector_selector_ray_first D next cover
  exact ⟨locate, hcover, hmeas, hray⟩

theorem exists_sector_selector {ι : Type*} [Fintype ι] [LinearOrder ι]
    (D : ι → Plane) (next : ι → ι)
    (cover : ∀ h, ∃ i, inSector (D i) (D (next i)) h) :
    ∃ locate : Plane → ι,
      (∀ h, inSector (D (locate h)) (D (next (locate h))) h) ∧
      (∀ i, MeasurableSet {h | locate h = i}) := by
  obtain ⟨locate, h₁, h₂, _⟩ := exists_sector_selector_ray D next cover
  exact ⟨locate, h₁, h₂⟩

/-- Every finite adjacent-sector cover gives a measurable kernel partition. -/
theorem populationGain_eq_sum_sectorKernel_of_cover
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {s τ : ℝ} {D : ι → Plane} (hτ : 0 < τ) (hD : ∀ i, unit (D i)) (next : ι → ι)
    (distinct : ∀ i, D i ≠ D (next i))
    (adjacent : ∀ i k, outsideSector (D i) (D (next i)) (D k))
    (cover : ∀ h, ∃ i, inSector (D i) (D (next i)) h) :
    ∃ locate : Plane → ι,
      (∀ h, inSector (D (locate h)) (D (next (locate h))) h) ∧
      (∀ i, MeasurableSet {h | locate h = i}) ∧
      populationGain s τ D = ∑ i, sectorKernel s τ D next locate i := by
  obtain ⟨locate, hlocate, hmeas⟩ := exists_sector_selector D next cover
  exact ⟨locate, hlocate, hmeas,
    populationGain_eq_sum_sectorKernel_measurable hτ hD next locate distinct adjacent hlocate hmeas⟩

/-- The attained optimum of the original unit-ball dictionary problem is
the sum of its adjacent-sector kernels. This includes every optimal
dictionary, so the gain formula applies to recovery ties. -/
theorem optimalDictionary_eq_sum_sectorKernel
    {ι : Type*} [Fintype ι] [LinearOrder ι] (hd : 2 ≤ Fintype.card ι)
    {s τ : ℝ} (hs : 0 < s) (hs' : s < 1) (hτ : 0 < τ) (hτ' : τ < Real.sqrt 2)
    (D : ι → Plane) (hD : admissible D)
    (hmax : ∀ E : ι → Plane, admissible E → populationGain s τ E ≤ populationGain s τ D) :
    ∃ (next : ι → ι) (locate : Plane → ι),
      (∀ h, inSector (D (locate h)) (D (next (locate h))) h) ∧
      (∀ i, MeasurableSet {h | locate h = i}) ∧
      populationGain s τ D = ∑ i, sectorKernel s τ D next locate i := by
  obtain ⟨hu, hinj⟩ :=
    MAIS.O45OptimalDictionaries.optimalDictionary_distinct_unit hs hs' hτ hτ' D hD hmax
  obtain ⟨next, hnext, hadj, hcover⟩ :=
    MAIS.O45CyclicCover.finite_unit_dictionary_cyclic_cover D hu hinj hd
  obtain ⟨locate, hlocate, hmeas, heq⟩ :=
    populationGain_eq_sum_sectorKernel_of_cover (s := s) hτ hu next hnext hadj hcover
  exact ⟨next, locate, hlocate, hmeas, heq⟩

/-- The two density integrals in a sparse coordinate difference. -/
def continuousPart (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, halfDensity s x * f x) +
    (∫ x in (0 : ℝ)..1, halfDensity s x * f (-x))

private theorem differenceExpectation_atom_add_continuousPart (s : ℝ) (f : ℝ → ℝ) :
    differenceExpectation s f = s ^ 2 * f 0 + continuousPart s f := by
  unfold differenceExpectation continuousPart
  ring

private theorem differenceIntegrable_const_mul {s : ℝ} {f : ℝ → ℝ}
    (hf : DifferenceIntegrable s f) (a : ℝ) : DifferenceIntegrable s (fun x => a * f x) := by
  constructor
  · simpa only [mul_left_comm] using hf.1.const_mul a
  · simpa only [mul_left_comm] using hf.2.const_mul a

private theorem differenceIntegrable_sub {s : ℝ} {f g : ℝ → ℝ}
    (hf : DifferenceIntegrable s f) (hg : DifferenceIntegrable s g) :
    DifferenceIntegrable s (fun x => f x - g x) := by
  constructor
  · simpa only [mul_sub] using hf.1.sub hg.1
  · simpa only [mul_sub] using hf.2.sub hg.2

private theorem differenceExpectation_add {s : ℝ} {f g : ℝ → ℝ}
    (hf : DifferenceIntegrable s f) (hg : DifferenceIntegrable s g) :
    differenceExpectation s (fun x => f x + g x) =
      differenceExpectation s f + differenceExpectation s g := by
  unfold differenceExpectation
  simp only [mul_add]
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2 hg.2]
  ring

private theorem differenceExpectation_const_mul (s a : ℝ) (f : ℝ → ℝ) :
    differenceExpectation s (fun x => a * f x) = a * differenceExpectation s f := by
  unfold differenceExpectation
  simp_rw [show ∀ x y : ℝ, x * (a * y) = a * (x * y) by
    intro x y
    ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- These four half-ray integrals are the contributions of the axes. They
use the sector selector exactly as the two-dimensional integral does. -/
def axialContribution (s : ℝ) (f : Plane → ℝ) : ℝ :=
  s ^ 2 * (continuousPart s (fun x => f (x, 0)) + continuousPart s (fun y => f (0, y)))

/-- Both coordinates are drawn from their density parts in this contribution. -/
def areaContribution (s : ℝ) (f : Plane → ℝ) : ℝ :=
  continuousPart s (fun x => continuousPart s (fun y => f (x, y)))

/-- The nested difference law separates into the atom, the four axial
half-rays, and the four quadrant density integrals. -/
theorem differenceExpectation_product_decomposes (s : ℝ) {f : Plane → ℝ}
    (hf : Measurable f) {C : ℝ}
    (hC : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖f p‖ ≤ C) :
    differenceExpectation s (fun x => differenceExpectation s (fun y => f (x, y))) =
      s ^ 4 * f (0, 0) + axialContribution s f + areaContribution s f := by
  let fx := fun x : ℝ => f (x, 0)
  let cy := fun x : ℝ => continuousPart s (fun y => f (x, y))
  have hfx : DifferenceIntegrable s fx :=
    differenceIntegrable_of_bound s (hf.comp (measurable_id.prodMk measurable_const))
      (fun x hx => hC (x, 0) ⟨hx, by simp⟩)
  have hcy : DifferenceIntegrable s cy := by
    have hi := differenceIntegrable_nested s hf hC
    have heq : cy = fun x => differenceExpectation s (fun y => f (x, y)) - s ^ 2 * fx x := by
      funext x
      rw [differenceExpectation_atom_add_continuousPart]
      dsimp [cy, fx]
      ring
    rw [heq]
    exact differenceIntegrable_sub hi (differenceIntegrable_const_mul hfx (s ^ 2))
  have heq : (fun x => differenceExpectation s (fun y => f (x, y))) =
      fun x => s ^ 2 * fx x + cy x := by
    funext x
    exact differenceExpectation_atom_add_continuousPart s _
  rw [heq, differenceExpectation_add (differenceIntegrable_const_mul hfx (s ^ 2)) hcy,
    differenceExpectation_const_mul, differenceExpectation_atom_add_continuousPart,
    differenceExpectation_atom_add_continuousPart]
  unfold axialContribution areaContribution
  dsimp [cy, fx]
  ring

private theorem twoRayGain_origin {τ : ℝ} (hτ : 0 ≤ τ) (u v : Plane) :
    twoRayGain τ u v (0, 0) = 0 := by
  simp [twoRayGain, pairGain, pairCode, dot, hτ]

/-- The atom at the origin makes no gain. Axial and bulk terms remain even
when a boundary of a sector contains an entire coordinate half-ray. -/
theorem sectorKernel_eq_axial_add_area {ι : Type*} [DecidableEq ι] (s : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (D : ι → Plane)
    (next : ι → ι) (locate : Plane → ι) (i : ι)
    (hlocate : MeasurableSet {h | locate h = i}) :
    sectorKernel s τ D next locate i =
      axialContribution s (sectorIntegrand τ D next locate i) +
      areaContribution s (sectorIntegrand τ D next locate i) := by
  have hf := sectorIntegrand_measurable τ D next locate i hlocate
  obtain ⟨C, _, hC⟩ := sectorIntegrand_bound_on_compact τ D next locate i
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_Icc)
  unfold sectorKernel
  rw [differenceExpectation_product_decomposes s hf hC]
  simp [sectorIntegrand, twoRayGain_origin hτ]

/-- Polynomial primitive for the weighted gain on one axial clipping
interval, where the gain is a quadratic in the radius. -/
def axialPrimitive (s a b c x : ℝ) : ℝ :=
  let q := 1 - s
  s ^ 2 * q * (a * x + (b - q * a) * x ^ 2 / 2 +
    (c - q * b) * x ^ 3 / 3 - q * c * x ^ 4 / 4)

/-- The axial weight is the density of the varying coordinate times the
probability that the other coordinate is zero. -/
theorem integral_axial_quadratic (s a b c l u : ℝ) :
    (∫ x in l..u, s ^ 2 * halfDensity s x * (a + b * x + c * x ^ 2)) =
      axialPrimitive s a b c u - axialPrimitive s a b c l := by
  have hderiv (x : ℝ) : HasDerivAt (axialPrimitive s a b c)
      (s ^ 2 * halfDensity s x * (a + b * x + c * x ^ 2)) x := by
    have h1 := (hasDerivAt_id x).const_mul a
    have h2 := (((hasDerivAt_pow 2 x).const_mul (b - (1 - s) * a))).div_const 2
    have h3 := (((hasDerivAt_pow 3 x).const_mul (c - (1 - s) * b))).div_const 3
    have h4 := (((hasDerivAt_pow 4 x).const_mul ((1 - s) * c))).div_const 4
    convert (((h1.add h2).add h3).sub h4).const_mul (s ^ 2 * (1 - s)) using 1
    · funext y; simp [axialPrimitive, Pi.add_apply, Pi.sub_apply, id_eq]
    · unfold halfDensity
      norm_num
      ring
  have hc : Continuous (fun x => s ^ 2 * halfDensity s x * (a + b * x + c * x ^ 2)) := by
    have h := continuous_halfDensity s
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hc.intervalIntegrable l u)

/-- Branch of the two-coefficient rule at the given margins. -/
def pairBranch (ρ P R : ℝ) : Fin 4 :=
  if P ≤ 0 ∧ R ≤ 0 then 0
  else if 0 ≤ P ∧ R - ρ * P ≤ 0 then 1
  else if 0 ≤ R ∧ P - ρ * R ≤ 0 then 2
  else 3

/-- Coefficients of the two-atom gain as a polynomial in the radius on one
branch of the active-set rule. The three entries are constant, linear,
and quadratic, in that order. -/
def pairBranchQuadratic (ρ p r τ : ℝ) (j : Fin 4) : ℝ × ℝ × ℝ :=
  match j.val with
  | 0 => (0, 0, 0)
  | 1 => (τ ^ 2, -2 * τ * p, p ^ 2)
  | 2 => (τ ^ 2, -2 * τ * r, r ^ 2)
  | _ => let d := 1 - ρ ^ 2
         (2 * τ ^ 2 * (1 - ρ) / d,
          2 * τ * (ρ - 1) * (p + r) / d,
          (p ^ 2 - 2 * ρ * p * r + r ^ 2) / d)

theorem pairGain_both_eq (ρ P R : ℝ) :
    pairGain ρ P R ((P - ρ * R) / (1 - ρ ^ 2)) ((R - ρ * P) / (1 - ρ ^ 2)) =
      (P ^ 2 - 2 * ρ * P * R + R ^ 2) / (1 - ρ ^ 2) := by
  by_cases h : 1 - ρ ^ 2 = 0
  · simp [h, pairGain]
  · unfold pairGain
    field_simp
    ring

/-- Along a given ray the pair gain on the currently selected branch is the
corresponding quadratic polynomial in the radius. -/
theorem twoRayGain_eq_pairBranchQuadratic (τ t : ℝ) (u v e : Plane) :
    let ρ := dot u v
    let p := dot u e
    let r := dot v e
    let a := pairBranchQuadratic ρ p r τ (pairBranch ρ (p * t - τ) (r * t - τ))
    twoRayGain τ u v (t • e) = a.1 + a.2.1 * t + a.2.2 * t ^ 2 := by
  have hu : dot u (t • e) = dot u e * t := by
    change u.1 * (t * e.1) + u.2 * (t * e.2) = _
    unfold dot
    ring
  have hv : dot v (t • e) = dot v e * t := by
    change v.1 * (t * e.1) + v.2 * (t * e.2) = _
    unfold dot
    ring
  dsimp only [twoRayGain]
  rw [hu, hv]
  unfold pairBranch pairCode
  split_ifs
  · simp [pairBranchQuadratic, pairGain]
  · simp [pairBranchQuadratic, pairGain]
    ring
  · simp [pairBranchQuadratic, pairGain]
    ring
  · rw [pairGain_both_eq]
    dsimp [pairBranchQuadratic]
    by_cases h : 1 - dot u v ^ 2 = 0
    · simp [h]
    · simp only [div_eq_mul_inv]
      ring

/-- A clipping interval with a fixed active-set branch has an explicit axial
contribution. Its lower endpoint may be zero, where the interval integral
does not charge the origin atom. -/
theorem integrate_axial_pair_branch (s τ : ℝ) (u v e : Plane) (j : Fin 4)
    {l r : ℝ} (hbranch : ∀ t ∈ uIoc l r,
      pairBranch (dot u v) (dot u e * t - τ) (dot v e * t - τ) = j) :
    let a := pairBranchQuadratic (dot u v) (dot u e) (dot v e) τ j
    (∫ t in l..r, s ^ 2 * halfDensity s t * twoRayGain τ u v (t • e)) =
      axialPrimitive s a.1 a.2.1 a.2.2 r - axialPrimitive s a.1 a.2.1 a.2.2 l := by
  dsimp only
  rw [← integral_axial_quadratic]
  apply intervalIntegral.integral_congr_ae
  refine Eventually.of_forall fun t ht => ?_
  have he := twoRayGain_eq_pairBranchQuadratic τ t u v e
  dsimp only at he
  rw [hbranch t ht] at he
  rw [he]

/-- For the ray-constant selector, a fixed clipping interval contributes its
primitive difference to exactly one sector, even on a shared boundary. -/
theorem integrate_axial_sector_branch {ι : Type*} [DecidableEq ι]
    (s τ : ℝ) (D : ι → Plane) (next : ι → ι) (locate : Plane → ι)
    (i : ι) (e : Plane) (j : Fin 4) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hstable : ∀ t : ℝ, 0 < t → locate (t • e) = locate e)
    (hbranch : ∀ t ∈ uIoc l r,
      pairBranch (dot (D i) (D (next i))) (dot (D i) e * t - τ)
        (dot (D (next i)) e * t - τ) = j) :
    let a := pairBranchQuadratic (dot (D i) (D (next i))) (dot (D i) e)
      (dot (D (next i)) e) τ j
    (∫ t in l..r, s ^ 2 * halfDensity s t * sectorIntegrand τ D next locate i (t • e)) =
      if locate e = i then
        axialPrimitive s a.1 a.2.1 a.2.2 r - axialPrimitive s a.1 a.2.1 a.2.2 l
      else 0 := by
  dsimp only
  have htpos {t : ℝ} (ht : t ∈ uIoc l r) : 0 < t := by
    rw [uIoc_of_le hlr] at ht
    exact hl.trans_lt ht.1
  by_cases hi : locate e = i
  · rw [ite_eq_left hi, ← integrate_axial_pair_branch s τ (D i) (D (next i)) e j hbranch]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun t ht => by
      simp [sectorIntegrand, hstable t (htpos ht), hi]
  · rw [ite_eq_right hi, ← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall fun t ht => by
      simp [sectorIntegrand, hstable t (htpos ht), hi]

theorem affine_guard_agrees_between_cuts (a b : ℝ) {l r x y : ℝ}
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hcut : a ≠ 0 → -b / a ∉ Ioo l r) :
    (a * x + b ≤ 0 ↔ a * y + b ≤ 0) ∧ (0 ≤ a * x + b ↔ 0 ≤ a * y + b) := by
  by_cases ha : a = 0
  · simp [ha]
  have he (t : ℝ) : a * t + b = a * (t - (-b / a)) := by
    field_simp
    ring
  rw [he x, he y]
  have hcut' : -b / a ≤ l ∨ r ≤ -b / a := by
    by_contra! h
    exact hcut ha h
  rcases hcut' with hlow | hhigh
  · have hx' := sub_pos.mpr (hlow.trans_lt hx.1)
    have hy' := sub_pos.mpr (hlow.trans_lt hy.1)
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · simp [(mul_neg_of_neg_of_pos ha' hx').le, (mul_neg_of_neg_of_pos ha' hy').le,
        (mul_neg_of_neg_of_pos ha' hx').not_ge, (mul_neg_of_neg_of_pos ha' hy').not_ge]
    · simp [(mul_pos ha' hx').le, (mul_pos ha' hy').le,
        (mul_pos ha' hx').not_ge, (mul_pos ha' hy').not_ge]
  · have hx' := sub_neg.mpr (hx.2.trans_le hhigh)
    have hy' := sub_neg.mpr (hy.2.trans_le hhigh)
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · simp [(mul_pos_of_neg_of_neg ha' hx').le, (mul_pos_of_neg_of_neg ha' hy').le,
        (mul_pos_of_neg_of_neg ha' hx').not_ge, (mul_pos_of_neg_of_neg ha' hy').not_ge]
    · simp [(mul_neg_of_pos_of_neg ha' hx').le, (mul_neg_of_pos_of_neg ha' hy').le,
        (mul_neg_of_pos_of_neg ha' hx').not_ge, (mul_neg_of_pos_of_neg ha' hy').not_ge]

/-- The pair branch is constant in an open interval with none of the four
affine guard roots. A constant guard imposes no cut. -/
theorem pairBranch_agrees_between_cuts (ρ p r τ : ℝ) {l u x y : ℝ}
    (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u)
    (hp : p ≠ 0 → τ / p ∉ Ioo l u)
    (hr : r ≠ 0 → τ / r ∉ Ioo l u)
    (hpr : p - ρ * r ≠ 0 → -(τ * (ρ - 1)) / (p - ρ * r) ∉ Ioo l u)
    (hrp : r - ρ * p ≠ 0 → -(τ * (ρ - 1)) / (r - ρ * p) ∉ Ioo l u) :
    pairBranch ρ (p * x - τ) (r * x - τ) = pairBranch ρ (p * y - τ) (r * y - τ) := by
  have h₁ := affine_guard_agrees_between_cuts p (-τ) hx hy (by simpa using hp)
  have h₂ := affine_guard_agrees_between_cuts r (-τ) hx hy (by simpa using hr)
  have h₃ := affine_guard_agrees_between_cuts (p - ρ * r) (τ * (ρ - 1)) hx hy hpr
  have h₄ := affine_guard_agrees_between_cuts (r - ρ * p) (τ * (ρ - 1)) hx hy hrp
  have he₃ (t : ℝ) : p * t - τ - ρ * (r * t - τ) = (p - ρ * r) * t + τ * (ρ - 1) := by ring
  have he₄ (t : ℝ) : r * t - τ - ρ * (p * t - τ) = (r - ρ * p) * t + τ * (ρ - 1) := by ring
  unfold pairBranch
  rw [he₃ x, he₃ y, he₄ x, he₄ y]
  simp only [h₃.1, h₄.1]
  simp only [sub_eq_add_neg, h₁.1, h₁.2, h₂.1, h₂.2]

end

#print axioms MAIS.O45Integrals.sectorIntegrand_nested_integrable
#print axioms MAIS.O45Integrals.populationGain_eq_sum_sectorKernel_measurable
#print axioms MAIS.O45Integrals.exists_sector_selector
#print axioms MAIS.O45Integrals.exists_sector_selector_ray
#print axioms MAIS.O45Integrals.exists_sector_selector_ray_first
#print axioms MAIS.O45Integrals.populationGain_eq_sum_sectorKernel_of_cover
#print axioms MAIS.O45Integrals.optimalDictionary_eq_sum_sectorKernel
#print axioms MAIS.O45Integrals.differenceExpectation_product_decomposes
#print axioms MAIS.O45Integrals.sectorKernel_eq_axial_add_area
#print axioms MAIS.O45Integrals.integral_axial_quadratic
#print axioms MAIS.O45Integrals.twoRayGain_eq_pairBranchQuadratic
#print axioms MAIS.O45Integrals.integrate_axial_pair_branch
#print axioms MAIS.O45Integrals.integrate_axial_sector_branch
#print axioms MAIS.O45Integrals.pairBranch_agrees_between_cuts

end MAIS.O45Integrals
