import MAISO51FiniteValues
import MAISRealQuantifierElimination

/-!
# O51 chamber predicates as real polynomial formulas

The free coordinates are sparsity, importance, penalty, baseline gain,
and the queried value. The three bound coordinates are the physical
weight ratio and the two normalized row biases. Gain and cutoff
queries use the same guard polynomials and corner masks as the
phase theorem.
-/

open MvPolynomial Set SignType
open MAIS.O51Candidates MAIS.O51Moments MAIS.O51Phase MAIS.O51Threshold
open MAIS.O51Attainment MAIS.O51LocalBoundary
open MAIS.O51FiniteValues MAIS.RealQuantifierElimination MAIS.PolynomialBranches
open scoped Polynomial

namespace MAIS.O51CandidateElimination

noncomputable section

/-- Free coordinates in the order `(S, I, penalty, K, value)`. -/
abbrev Parameters := Fin 5

def parameterValues (S I penalty K value : ℝ) : Parameters → ℝ :=
  ![S, I, penalty, K, value]

private abbrev ChartVariables := Option (Option (Option Parameters))
private abbrev ChartPolynomial := MvPolynomial ChartVariables ℚ
private abbrev Chamber := Bool × Fin 4 × Fin 4

private def chartIndex (i : Fin 3) : ChartVariables :=
  ![none, some none, some (some none)] i

private def chart : ChartPolynomial × ChartPolynomial × ChartPolynomial :=
  (X (chartIndex 0), X (chartIndex 1), X (chartIndex 2))

private def parameter (i : Parameters) : ChartPolynomial := X (some (some (some i)))

private def environment (p : Parameters → ℝ) (x : MixedChart) (j : ChartVariables) : ℝ :=
  j.elim x.1 (fun k => k.elim x.2.1 (fun l => l.elim x.2.2 p))

private theorem environment_diff (p : Parameters → ℝ) (j : ChartVariables) :
    Differentiable ℝ (fun x : MixedChart => environment p x j) := by
  rcases j with _ | (_ | (_ | j)) <;> simp only [environment, Option.elim_none, Option.elim_some] <;> fun_prop

private theorem environment_line (p : Parameters → ℝ) (x : MixedChart) (i : Fin 3) (t : ℝ) :
    environment p (x + t • axis i) =
      fun j => environment p x j + t * (if j = chartIndex i then 1 else 0) := by
  funext j
  fin_cases i <;> rcases j with _ | (_ | (_ | j)) <;>
    simp [environment, axis, chartIndex, smul_eq_mul]

private def allOf {ι α : Type*} [Fintype α] (f : α → Formula ι) : Formula ι :=
  (Finset.univ : Finset α).toList.foldr (fun a acc => .and (f a) acc) (.constant true)

@[simp] private theorem holds_allOf {ι α : Type*} [Fintype α]
    (f : α → Formula ι) (x : ι → ℝ) : (allOf f).Holds x ↔ ∀ a, (f a).Holds x := by
  have h (l : List α) :
      (l.foldr (fun a acc => Formula.and (f a) acc) (Formula.constant true)).Holds x ↔
        ∀ a ∈ l, (f a).Holds x := by
    induction l with
    | nil => simp [Formula.Holds]
    | cons a l ih => simp [Formula.Holds, ih]
  simp [allOf, h]

private def anyOf {ι α : Type*} [Fintype α] (f : α → Formula ι) : Formula ι :=
  .not (allOf fun a => .not (f a))

@[simp] private theorem holds_anyOf {ι α : Type*} [Fintype α]
    (f : α → Formula ι) (x : ι → ℝ) : (anyOf f).Holds x ↔ ∃ a, (f a).Holds x := by
  classical
  simp only [anyOf, Formula.Holds, holds_allOf, not_forall, not_not]

private def positive {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .atom p 1
private def nonnegative {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .not (.atom p (-1))
private def equalsZero {ι : Type*} (p : MvPolynomial ι ℚ) : Formula ι := .atom p 0

@[simp] private theorem holds_positive {ι : Type*} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (positive p).Holds x ↔ 0 < aeval x p := sign_eq_one_iff

@[simp] private theorem holds_nonnegative {ι : Type*} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (nonnegative p).Holds x ↔ 0 ≤ aeval x p := sign_eq_neg_one_iff.not.trans not_lt

@[simp] private theorem holds_equalsZero {ι : Type*} (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    (equalsZero p).Holds x ↔ aeval x p = 0 := sign_eq_zero_iff

private def orElse {ι : Type*} (f g : Formula ι) : Formula ι := .not (.and (.not f) (.not g))

private theorem holds_orElse {ι : Type*} (f g : Formula ι) (x : ι → ℝ) :
    (orElse f g).Holds x ↔ f.Holds x ∨ g.Holds x := by
  classical
  change ¬(¬f.Holds x ∧ ¬g.Holds x) ↔ _
  tauto

private def withChart (f : Formula ChartVariables) : Formula Parameters := .exists_ (.exists_ (.exists_ f))

@[simp] private theorem holds_withChart (f : Formula ChartVariables) (p : Parameters → ℝ) :
    (withChart f).Holds p ↔ ∃ x : MixedChart, f.Holds (environment p x) := by
  constructor
  · rintro ⟨k, h, t, hbody⟩
    exact ⟨(t,h,k), hbody⟩
  · rintro ⟨⟨t,h,k⟩, hbody⟩
    exact ⟨k,h,t,hbody⟩

private def chamberP (c : Chamber) : ChartPolynomial :=
  paperChamberP (parameter 0) (parameter 1) c.1 c.2.1 c.2.2 chart

private def chamberQ (c : Chamber) : ChartPolynomial :=
  paperChamberQ (parameter 0) (parameter 1) c.1 c.2.1 c.2.2 chart

@[simp] private theorem eval_chamberP (c : Chamber) (p : Parameters → ℝ) (x : MixedChart) :
    aeval (environment p x) (chamberP c) = paperChamberP (p 0) (p 1) c.1 c.2.1 c.2.2 x := by
  simpa [chamberP, chart, chartIndex, parameter, environment] using
    map_paperChamberP (aeval (environment p x)).toRingHom (parameter 0) (parameter 1)
      c.1 c.2.1 c.2.2 chart

@[simp] private theorem eval_chamberQ (c : Chamber) (p : Parameters → ℝ) (x : MixedChart) :
    aeval (environment p x) (chamberQ c) = paperChamberQ (p 0) (p 1) c.1 c.2.1 c.2.2 x := by
  simpa [chamberQ, chart, chartIndex, parameter, environment] using
    map_paperChamberQ (aeval (environment p x)).toRingHom (parameter 0) (parameter 1)
      c.1 c.2.1 c.2.2 chart

@[simp] private theorem eval_guard (c : Chamber) (p : Parameters → ℝ) (x : MixedChart) (i : Fin 8) :
    aeval (environment p x) (o51ClippingGuard c.1 c.2.1 c.2.2 chart i) =
      o51ClippingGuard c.1 c.2.1 c.2.2 x i := by
  simpa [chart, chartIndex, environment] using
    map_o51ClippingGuard (aeval (environment p x)).toRingHom c.1 c.2.1 c.2.2 chart i

private def ratioFormula (N D : ChartPolynomial) : Formula ChartVariables :=
  .and (positive D) (.and (equalsZero (N - parameter 4 * D))
    (allOf fun i => equalsZero (pderiv (chartIndex i) N - parameter 4 * pderiv (chartIndex i) D)))

private theorem holds_ratioFormula (N D : ChartPolynomial) (p : Parameters → ℝ) (x : MixedChart) :
    (ratioFormula N D).Holds (environment p x) ↔
      StationaryRatio (fun y => aeval (environment p y) N) (fun y => aeval (environment p y) D) x (p 4) := by
  rw [stationaryRatio_iff_partialEvaluation (environment p) (environment_diff p)
    chartIndex (environment_line p)]
  simp [ratioFormula, Formula.Holds, parameter, environment, sub_eq_zero]

private def feasibleChart (c : Chamber) : Formula ChartVariables :=
  .and (allOf fun i => nonnegative (o51ClippingGuard c.1 c.2.1 c.2.2 chart i))
    (.and (positive chart.1) (positive (chamberP c)))

private theorem holds_feasibleChart (c : Chamber) {p : Parameters → ℝ} {x : MixedChart}
    (hS : 0 ≤ p 0) (hS' : p 0 ≤ 1) :
    (feasibleChart c).Holds (environment p x) ↔
      (∀ i, 0 ≤ o51ClippingGuard c.1 c.2.1 c.2.2 x i) ∧ 0 < x.1 ∧ 0 < mixedCross (p 0) (p 1) x := by
  have ht_eval : aeval (environment p x) chart.1 = x.1 := by
    simp [chart, chartIndex, environment]
  simp only [feasibleChart, Formula.Holds, holds_allOf, holds_nonnegative, holds_positive,
    eval_guard, eval_chamberP, ht_eval]
  refine and_congr_right (fun hg => and_congr_right (fun ht => ?_))
  rw [(paperChamberPQ_eq (p 0) (p 1) hg).1, (paperPQ_eq hS hS' (p 1) x ht).1]
  exact mul_pos_iff_of_pos_left (mul_pos (by norm_num) ht)

private def gainBody (c : Chamber) : Formula ChartVariables :=
  .and (feasibleChart c) (ratioFormula ((chamberP c)^2)
    (24 * chart.1 * (chamberQ c + 48 * parameter 2 * chart.1^3)))

private theorem holds_gainBody (c : Chamber) {p : Parameters → ℝ} {x : MixedChart}
    (hS : 0 ≤ p 0) (hS' : p 0 ≤ 1) :
    (gainBody c).Holds (environment p x) ↔
      ((∀ i, 0 ≤ o51ClippingGuard c.1 c.2.1 c.2.2 x i) ∧ 0 < x.1 ∧ 0 < mixedCross (p 0) (p 1) x) ∧
      StationaryRatio (fun y => (paperChamberP (p 0) (p 1) c.1 c.2.1 c.2.2 y)^2)
        (fun y => 24 * y.1 * (paperChamberQ (p 0) (p 1) c.1 c.2.1 c.2.2 y +
          48 * p 2 * y.1^3)) x (p 4) := by
  simp [gainBody, Formula.Holds, holds_feasibleChart c hS hS', holds_ratioFormula, chart,
    chartIndex, parameter, environment]

private def cutoffBody (c : Chamber) : Formula ChartVariables :=
  .and (feasibleChart c)
    (ratioFormula ((chamberP c)^2 - 24 * parameter 3 * chart.1 * chamberQ c)
      (1152 * parameter 3 * chart.1^4))

private theorem holds_cutoffBody (c : Chamber) {p : Parameters → ℝ} {x : MixedChart}
    (hS : 0 ≤ p 0) (hS' : p 0 ≤ 1) :
    (cutoffBody c).Holds (environment p x) ↔
      ((∀ i, 0 ≤ o51ClippingGuard c.1 c.2.1 c.2.2 x i) ∧ 0 < x.1 ∧ 0 < mixedCross (p 0) (p 1) x) ∧
      StationaryRatio (fun y => (paperChamberP (p 0) (p 1) c.1 c.2.1 c.2.2 y)^2 -
        24 * p 3 * y.1 * paperChamberQ (p 0) (p 1) c.1 c.2.1 c.2.2 y)
        (fun y => 1152 * p 3 * y.1^4) x (p 4) := by
  simp [cutoffBody, Formula.Holds, holds_feasibleChart c hS hS', holds_ratioFormula, chart,
    chartIndex, parameter, environment]

/-- The baseline value and guarded mixed stationary gain values. -/
def gainCandidateFormula : Formula Parameters :=
  orElse (equalsZero (X 4 - X 3))
    (.and (nonnegative (X 4 - X 3)) (anyOf fun c : Chamber => withChart (gainBody c)))

/-- The guarded positive values in the cutoff candidate set. -/
def cutoffCandidateFormula : Formula Parameters :=
  .and (positive (X 4)) (anyOf fun c : Chamber => withChart (cutoffBody c))

theorem gainCandidateFormula_correct {S I penalty K z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    gainCandidateFormula.Holds (parameterValues S I penalty K z) ↔ z ∈ paperGainCandidates S I penalty K := by
  let p := parameterValues S I penalty K z
  have hs : 0 ≤ p 0 := hS
  have hs' : p 0 ≤ 1 := hS'
  change gainCandidateFormula.Holds p ↔ _
  rw [gainCandidateFormula, holds_orElse]
  simp only [Formula.Holds, holds_equalsZero, holds_nonnegative, holds_anyOf, holds_withChart,
    holds_gainBody _ hs hs', map_sub, aeval_X, sub_nonneg, sub_eq_zero]
  change (z = K ∨ K ≤ z ∧ _) ↔ _
  rw [paperGainCandidates, Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨hk, ⟨large,j,l⟩, x, ⟨hg, ht, hm⟩, hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, large, j, l, hg, ht, hm, hk, hr⟩
  · rintro (rfl | ⟨x, large, j, l, hg, ht, hm, hk, hr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hk, (large,j,l), x, ⟨hg, ht, hm⟩, hr⟩

theorem cutoffCandidateFormula_correct {S I z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    cutoffCandidateFormula.Holds (parameterValues S I 0 (constantLoss S I - baseline S I) z) ↔
      z ∈ cutoffCandidates S I := by
  let p := parameterValues S I 0 (constantLoss S I - baseline S I) z
  have hs : 0 ≤ p 0 := hS
  have hs' : p 0 ≤ 1 := hS'
  change cutoffCandidateFormula.Holds p ↔ _
  simp only [cutoffCandidateFormula, Formula.Holds, holds_positive, aeval_X, holds_anyOf,
    holds_withChart, holds_cutoffBody _ hs hs']
  change (0 < z ∧ _) ↔ _
  unfold cutoffCandidates
  constructor
  · rintro ⟨hz, ⟨large,j,l⟩, x, ⟨hg, ht, hm⟩, hr⟩
    exact ⟨hz, x, large, j, l, hg, ht, hm, hr⟩
  · rintro ⟨hz, x, large, j, l, hg, ht, hm, hr⟩
    exact ⟨hz, (large,j,l), x, ⟨hg, ht, hm⟩, hr⟩

/-- A quantifier-free test for membership in the original gain list. -/
theorem gainCandidate_eliminate_correct {S I penalty K z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    gainCandidateFormula.eliminate.run (parameterValues S I penalty K z) = true ↔
      z ∈ paperGainCandidates S I penalty K :=
  (Formula.eliminate_correct _ _).trans (gainCandidateFormula_correct hS hS')

/-- A quantifier-free test for membership in the original cutoff list. -/
theorem cutoffCandidate_eliminate_correct {S I z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    cutoffCandidateFormula.eliminate.run (parameterValues S I 0 (constantLoss S I - baseline S I) z) = true ↔
      z ∈ cutoffCandidates S I :=
  (Formula.eliminate_correct _ _).trans (cutoffCandidateFormula_correct hS hS')

private def valueVariable (i : Parameters) : Option Parameters :=
  if i = 4 then none else some i

private theorem valueVariable_assignment (S I penalty K z : ℝ) :
    (fun i => Option.elim i z (parameterValues S I penalty K 0)) ∘ valueVariable =
      parameterValues S I penalty K z := by
  funext i
  fin_cases i <;> rfl

private theorem holds_valueVariable (f : Formula Parameters) (S I penalty K z : ℝ) :
    (f.rename valueVariable).Holds (fun i => Option.elim i z (parameterValues S I penalty K 0)) ↔
      f.Holds (parameterValues S I penalty K z) := by
  rw [Formula.holds_rename, valueVariable_assignment]

/-- Extract the gain candidates by testing the roots of the specialized
univariate sign polynomials. -/
def gainValues (S I penalty K : ℝ) : Finset ℝ :=
  finiteValues (gainCandidateFormula.rename valueVariable).eliminate (parameterValues S I penalty K 0)

/-- Extract the cutoff candidates by the same root filter. -/
def cutoffValues (S I : ℝ) : Finset ℝ :=
  finiteValues (cutoffCandidateFormula.rename valueVariable).eliminate
    (parameterValues S I 0 (constantLoss S I - baseline S I) 0)

theorem mem_gainValues_iff {S I penalty K z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    z ∈ gainValues S I penalty K ↔ z ∈ paperGainCandidates S I penalty K := by
  have he (z : ℝ) : (gainCandidateFormula.rename valueVariable).eliminate.run
      (fun i => Option.elim i z (parameterValues S I penalty K 0)) = true ↔
        z ∈ paperGainCandidates S I penalty K :=
    (Formula.eliminate_correct _ _).trans
      ((holds_valueVariable _ _ _ _ _ _).trans (gainCandidateFormula_correct hS hS'))
  have hf : {z : ℝ | (gainCandidateFormula.rename valueVariable).eliminate.run
      (fun i => Option.elim i z (parameterValues S I penalty K 0)) = true}.Finite := by
    simpa only [he] using paperGainCandidates_finite S I penalty K
  exact (mem_finiteValues_iff _ _ hf _).trans (he z)

theorem mem_cutoffValues_iff {S I z : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    z ∈ cutoffValues S I ↔ z ∈ cutoffCandidates S I := by
  let p := parameterValues S I 0 (constantLoss S I - baseline S I) 0
  have he (z : ℝ) : (cutoffCandidateFormula.rename valueVariable).eliminate.run
      (fun i => Option.elim i z p) = true ↔ z ∈ cutoffCandidates S I :=
    (Formula.eliminate_correct _ _).trans
      ((holds_valueVariable _ _ _ _ _ _).trans (cutoffCandidateFormula_correct hS hS'))
  have hf : {z : ℝ | (cutoffCandidateFormula.rename valueVariable).eliminate.run
      (fun i => Option.elim i z p) = true}.Finite := by
    simpa only [he] using cutoffCandidates_finite S I
  exact (mem_finiteValues_iff _ _ hf _).trans (he z)

private theorem gainValues_nonempty {S I penalty K : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    (gainValues S I penalty K).Nonempty :=
  ⟨K, (mem_gainValues_iff hS hS').mpr (Set.mem_insert _ _)⟩

/-- Greatest value in the verified gain list, which includes the pure gain. -/
def selectedGain (S I penalty K : ℝ) (hS : 0 ≤ S) (hS' : S ≤ 1) : ℝ :=
  (gainValues S I penalty K).max' (gainValues_nonempty hS hS')

/-- Greatest of the verified cutoff values, zero, and the local endpoint. -/
def selectedCutoff (S I endpoint : ℝ) : ℝ := by
  classical
  exact (insert 0 (insert endpoint (cutoffValues S I))).max' ⟨0, Finset.mem_insert_self _ _⟩

theorem selectedGain_isGreatest {S I penalty K : ℝ} (hS : 0 ≤ S) (hS' : S ≤ 1) :
    IsGreatest (paperGainCandidates S I penalty K) (selectedGain S I penalty K hS hS') := by
  have h : ((gainValues S I penalty K : Finset ℝ) : Set ℝ) =
      paperGainCandidates S I penalty K := Set.ext fun _ => mem_gainValues_iff hS hS'
  rw [← h]
  exact Finset.isGreatest_max' (gainValues S I penalty K) (gainValues_nonempty hS hS')

/-- The greatest extracted gain is attained by a global minimizer of the
original physical objective. -/
theorem selectedGain_realized {S I penalty : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty) :
    ∃ x : Network, (∀ y, energy S I penalty x ≤ energy S I penalty y) ∧
      selectedGain S I penalty (constantLoss S I - baseline S I) hS.le hS'.le =
        constantLoss S I - energy S I penalty x := by
  obtain ⟨x, hmin, hmax⟩ := phase_value_attained hS hS' hI hp
  exact ⟨x, hmin, (selectedGain_isGreatest hS.le hS'.le).unique hmax⟩

/-- The extracted gain characterizes the full set of physical minimizers. -/
theorem selectedGain_eq_iff_global {S I penalty : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < penalty) (x : Network) :
    selectedGain S I penalty (constantLoss S I - baseline S I) hS.le hS'.le =
      constantLoss S I - energy S I penalty x ↔
      ∀ y, energy S I penalty x ≤ energy S I penalty y := by
  obtain ⟨xmin, hmin, hgain⟩ := selectedGain_realized hS hS' hI hp
  rw [hgain]
  constructor
  · intro h y
    exact (sub_right_inj.mp h).symm.le.trans (hmin y)
  · intro h
    rw [le_antisymm (hmin x) (h xmin)]

/-- The cutoff obtained by root extraction and comparison equals the
physical threshold at the paper's unique admissible local root. -/
theorem selectedCutoff_eq_threshold {S I root : ℝ} (hS : 0 < S) (hS' : S < 1) (hI : 0 < I)
    (hl : root ∈ Ioo 0 (mean S)) (hr : stationary S root = 0) :
    selectedCutoff S I (localEndpoint S I root) = threshold S I := by
  classical
  let endpoint := localEndpoint S I root
  have h : (↑(insert 0 (insert endpoint (cutoffValues S I))) : Set ℝ) =
      insert 0 (insert endpoint (cutoffCandidates S I)) := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff,
      mem_cutoffValues_iff hS.le hS'.le]
  have hmax : IsGreatest (insert 0 (insert endpoint (cutoffCandidates S I)))
      (selectedCutoff S I endpoint) := by
    simpa only [selectedCutoff, h] using
      Finset.isGreatest_max' (insert 0 (insert endpoint (cutoffValues S I)))
        ⟨0, Finset.mem_insert_self _ _⟩
  exact hmax.unique (threshold_isGreatest_with_localEndpoint hS hS' hI hl hr)

private def endpointPolynomial (S : ℝ) : ℝ[X] :=
  Polynomial.C (S * (1 - S)) * Polynomial.X ^ 2 +
    Polynomial.C ((1 - S) / 2 + 2 * S ^ 2) * Polynomial.X -
    Polynomial.C ((1 - S) ^ 2 / 4)

@[simp] private theorem eval_endpointPolynomial (S z : ℝ) :
    (endpointPolynomial S).eval z = stationary S z := by
  simp [endpointPolynomial, stationary]

private theorem endpointPolynomial_ne_zero {S : ℝ} (hS : S < 1) :
    endpointPolynomial S ≠ 0 := by
  intro h
  have hz : stationary S 0 = 0 := by
    rw [← eval_endpointPolynomial, h, Polynomial.eval_zero]
  have hp : 0 < (1 - S) ^ 2 / 4 := div_pos (sq_pos_of_pos (sub_pos.mpr hS)) (by norm_num)
  simp [stationary] at hz
  linarith

private def localRoots (S : ℝ) : Finset ℝ :=
  (endpointPolynomial S).roots.toFinset.filter fun r => r ∈ Ioo 0 (mean S)

private theorem mem_localRoots_iff {S r : ℝ} (hS : S < 1) :
    r ∈ localRoots S ↔ r ∈ Ioo 0 (mean S) ∧ stationary S r = 0 := by
  rw [localRoots, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots (endpointPolynomial_ne_zero hS), Polynomial.IsRoot.def,
    eval_endpointPolynomial, and_comm]

private theorem localRoots_nonempty {S : ℝ} (hS : 0 < S) (hS' : S < 1) :
    (localRoots S).Nonempty := by
  obtain ⟨r, hr, he⟩ := stationary_exists S hS hS'
  exact ⟨r, (mem_localRoots_iff hS').mpr ⟨hr, he⟩⟩

/-- The cutoff selected from real roots of the explicit local quadratic and
the univariate sign-test polynomials. The admissible local root is unique
by the physical endpoint theorem. -/
def thresholdFromRoots (S I : ℝ) (hS : 0 < S) (hS' : S < 1) : ℝ :=
  selectedCutoff S I (localEndpoint S I ((localRoots S).max' (localRoots_nonempty hS hS')))

theorem thresholdFromRoots_eq {S I : ℝ} (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) :
    thresholdFromRoots S I hS hS' = threshold S I := by
  have hm := (mem_localRoots_iff hS').mp (Finset.max'_mem (localRoots S) (localRoots_nonempty hS hS'))
  exact selectedCutoff_eq_threshold hS hS' hI hm.1 hm.2

/-- At a positive extracted cutoff, membership in the mixed list detects a
physical pure/mixed tie. -/
theorem thresholdFromRoots_mem_cutoffValues_iff {S I : ℝ}
    (hS : 0 < S) (hS' : S < 1) (hI : 0 < I) (hp : 0 < thresholdFromRoots S I hS hS') :
    thresholdFromRoots S I hS hS' ∈ cutoffValues S I ↔
      ∃ x : Network, ¬Pure x ∧ energy S I (thresholdFromRoots S I hS hS') x = baseline S I := by
  rw [thresholdFromRoots_eq hS hS' hI] at hp ⊢
  exact (mem_cutoffValues_iff hS.le hS'.le).trans (threshold_root_iff_mixed_tie hS hS' hI hp)

end

#print axioms MAIS.O51CandidateElimination.gainCandidateFormula_correct
#print axioms MAIS.O51CandidateElimination.cutoffCandidateFormula_correct
#print axioms MAIS.O51CandidateElimination.gainCandidate_eliminate_correct
#print axioms MAIS.O51CandidateElimination.cutoffCandidate_eliminate_correct
#print axioms MAIS.O51CandidateElimination.mem_gainValues_iff
#print axioms MAIS.O51CandidateElimination.mem_cutoffValues_iff
#print axioms MAIS.O51CandidateElimination.selectedGain_isGreatest
#print axioms MAIS.O51CandidateElimination.selectedGain_realized
#print axioms MAIS.O51CandidateElimination.selectedGain_eq_iff_global
#print axioms MAIS.O51CandidateElimination.selectedCutoff_eq_threshold
#print axioms MAIS.O51CandidateElimination.thresholdFromRoots_eq
#print axioms MAIS.O51CandidateElimination.thresholdFromRoots_mem_cutoffValues_iff

end MAIS.O51CandidateElimination
