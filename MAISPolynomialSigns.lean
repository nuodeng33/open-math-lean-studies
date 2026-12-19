module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Data.Sign.Basic
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Finite witnesses for univariate polynomial sign tests

The roots of the product of the nonconstant polynomials divide the real
line into sign regions. Rolle's theorem supplies a test point in each
bounded gap, and the leading terms supply the two end sign vectors.
-/

open Filter Polynomial Set
open scoped Polynomial

namespace MAIS.PolynomialSigns

noncomputable section

/-- The sign pattern of the evaluated polynomials in index order. -/
def signs {ι : Type*} (p : ι → ℝ[X]) (x : ℝ) : ι → SignType :=
  fun i => SignType.sign ((p i).eval x)

/-- The signs of the leading monomials as the variable tends to positive or
negative infinity. At the negative end, odd degrees reverse the sign. -/
def endSigns {K ι : Type*} [Field K] [LinearOrder K] (p : ι → K[X]) (right : Bool) : ι → SignType :=
  fun i => SignType.sign ((p i).leadingCoeff * (if right then 1 else -1) ^ (p i).natDegree)

private theorem eventually_sign_atTop (p : ℝ[X]) :
    ∀ᶠ x in atTop, SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  by_cases hd : p.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero hd
    exact Eventually.of_forall fun x => by rw [he, eval_C, leadingCoeff_C]
  have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  have hn : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt hdeg)
  rcases hn.lt_or_gt with hn | hp
  · have h : ∀ᶠ x in atTop, p.eval x < 0 :=
      (p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hn.le).eventually_lt_atBot 0
    filter_upwards [h] with x hx using (sign_neg hx).trans (sign_neg hn).symm
  · have h : ∀ᶠ x in atTop, 0 < p.eval x :=
      (p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hp.le).eventually_gt_atTop 0
    filter_upwards [h] with x hx using (sign_pos hx).trans (sign_pos hp).symm

theorem eventually_endSigns_right {ι : Type*} [Finite ι] (p : ι → ℝ[X]) :
    ∀ᶠ x in atTop, signs p x = endSigns p true := by
  have h := eventually_all.mpr (fun i => eventually_sign_atTop (p i))
  filter_upwards [h] with x hx
  funext i
  simpa [signs, endSigns] using hx i

theorem eventually_endSigns_left {ι : Type*} [Finite ι] (p : ι → ℝ[X]) :
    ∀ᶠ x in atBot, signs p x = endSigns p false := by
  have hp (i : ι) : ∀ᶠ x : ℝ in atBot,
      SignType.sign ((p i).eval x) = endSigns p false i := by
    let q := (p i).comp (-X)
    have h := tendsto_neg_atBot_atTop.eventually (eventually_sign_atTop q)
    filter_upwards [h] with x hx
    simpa [q, endSigns, eval_comp, leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0)]
      using hx
  filter_upwards [eventually_all.mpr hp] with x hx
  exact funext hx

/-- Constants, including zero polynomials, do not cut the real line. -/
def cuttingPolynomial {K ι : Type*} [Field K] [Fintype ι] (p : ι → K[X]) : K[X] :=
  ∏ i ∈ Finset.univ.filter (fun i => (p i).natDegree ≠ 0), p i

theorem cuttingPolynomial_ne_zero {K ι : Type*} [Field K] [Fintype ι] (p : ι → K[X]) :
    cuttingPolynomial p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi hz
  exact (Finset.mem_filter.mp hi).2 (by simp [hz])

private theorem isRoot_cuttingPolynomial {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (i : ι) (hi : (p i).natDegree ≠ 0) {x : ℝ} (hx : (p i).eval x = 0) :
    (cuttingPolynomial p).IsRoot x := by
  have h : i ∈ Finset.univ.filter (fun j => (p j).natDegree ≠ 0) := by simp [hi]
  change (cuttingPolynomial p).eval x = 0
  unfold cuttingPolynomial
  rw [eval_prod]
  exact Finset.prod_eq_zero h hx

private theorem sign_eq_of_no_cut {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) (a b : ℝ)
    (h : ∀ x ∈ uIcc a b, ¬(cuttingPolynomial p).IsRoot x) :
    signs p a = signs p b := by
  funext i
  change SignType.sign ((p i).eval a) = SignType.sign ((p i).eval b)
  by_cases hi : (p i).natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hi, eval_C, eval_C]
  have hn (x : ℝ) (hx : x ∈ uIcc a b) : (p i).eval x ≠ 0 :=
    fun hx' => h x hx (isRoot_cuttingPolynomial p i hi hx')
  have hab : 0 ∉ uIcc ((p i).eval a) ((p i).eval b) := by
    intro hzero
    obtain ⟨c, hc, hcz⟩ := intermediate_value_uIcc (p i).continuous.continuousOn hzero
    exact hn c hc hcz
  have hna := hn a left_mem_uIcc
  have hnb := hn b right_mem_uIcc
  rcases hna.lt_or_gt with ha | ha <;> rcases hnb.lt_or_gt with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · exact (hab (by rw [uIcc_of_le (ha.trans hb).le]; exact ⟨ha.le, hb.le⟩)).elim
  · exact (hab (by rw [uIcc_comm, uIcc_of_le (hb.trans ha).le]; exact ⟨hb.le, ha.le⟩)).elim
  · rw [sign_pos ha, sign_pos hb]

/-- The finite root test combines all cutting roots and all derivative roots.
The two end tests in `exists_satisfying_iff` handle the unbounded gaps. -/
def testRoots {ι : Type*} [Fintype ι] (p : ι → ℝ[X]) : Finset ℝ := by
  classical
  let P := cuttingPolynomial p
  exact P.roots.toFinset ∪ P.derivative.roots.toFinset

/-- An arbitrary Boolean predicate of the signs is feasible exactly when it
accepts a finite root representative or one of the two leading-term patterns. -/
theorem exists_satisfying_iff {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (accepts : (ι → SignType) → Prop) :
    (∃ x, accepts (signs p x)) ↔
      accepts (endSigns p false) ∨ accepts (endSigns p true) ∨
        ∃ x ∈ testRoots p, accepts (signs p x) := by
  classical
  let P := cuttingPolynomial p
  let roots := P.roots.toFinset
  have hroot (x : ℝ) : x ∈ roots ↔ P.IsRoot x :=
    Multiset.mem_toFinset.trans (mem_roots (cuttingPolynomial_ne_zero p))
  obtain ⟨leftEnd, hleft⟩ := eventually_atBot.mp (eventually_endSigns_left p)
  obtain ⟨rightEnd, hright⟩ := eventually_atTop.mp (eventually_endSigns_right p)
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : x ∈ roots
    · exact Or.inr (Or.inr ⟨x, Finset.mem_union_left _ h, hx⟩)
    let lower := roots.filter (· < x)
    let upper := roots.filter (x < ·)
    by_cases hl : lower.Nonempty
    · by_cases hu : upper.Nonempty
      · let l := lower.max' hl
        let u := upper.min' hu
        have hlmem := Finset.mem_filter.mp (lower.max'_mem hl)
        have humem := Finset.mem_filter.mp (upper.min'_mem hu)
        have hld : l < x := hlmem.2
        have hud : x < u := humem.2
        have hlr := (hroot l).mp hlmem.1
        have hur := (hroot u).mp humem.1
        have hP' : P.derivative ≠ 0 := by
          intro hz
          have hc := eq_C_of_derivative_eq_zero hz
          have he := hlr
          rw [IsRoot.def, hc, eval_C] at he
          exact cuttingPolynomial_ne_zero p (show P = 0 by rw [hc, he, C_0])
        obtain ⟨z, hz, hdz⟩ :=
          exists_deriv_eq_zero (hld.trans hud) P.continuousOn (hlr.trans hur.symm)
        have hmem : z ∈ P.derivative.roots.toFinset := by
          rwa [Multiset.mem_toFinset, mem_roots hP', IsRoot.def, ← P.deriv]
        have hsign : signs p x = signs p z := by
          apply sign_eq_of_no_cut
          intro y hy hzy
          have hyr := (hroot y).mpr hzy
          have hy' : y ∈ Ioo l u := (Icc_subset_Ioo (lt_min hld hz.1)
            (max_lt hud hz.2)) hy
          rcases lt_trichotomy y x with hyx | rfl | hxy
          · exact hy'.1.not_ge (lower.le_max' _ (Finset.mem_filter.mpr ⟨hyr, hyx⟩))
          · exact h hyr
          · exact hy'.2.not_ge (upper.min'_le _ (Finset.mem_filter.mpr ⟨hyr, hxy⟩))
        exact Or.inr (Or.inr ⟨z, Finset.mem_union_right _ hmem, hsign ▸ hx⟩)
      · let y := max x rightEnd
        have hs : signs p x = signs p y := by
          apply sign_eq_of_no_cut
          intro z hz hzr
          have hzr' := (hroot z).mpr hzr
          have hxz : x ≤ z := ((uIcc_of_le (le_max_left x rightEnd)) ▸ hz).1
          rcases hxz.eq_or_lt with h' | h'
          · exact h (h'.symm ▸ hzr')
          · exact hu ⟨z, Finset.mem_filter.mpr ⟨hzr', h'⟩⟩
        exact Or.inr (Or.inl ((hs.trans (hright y (le_max_right x rightEnd))) ▸ hx))
    · let y := min x leftEnd
      have hs : signs p x = signs p y := by
        apply sign_eq_of_no_cut
        intro z hz hzr
        have hzr' := (hroot z).mpr hzr
        have hzx : z ≤ x := ((uIcc_of_ge (min_le_left x leftEnd)) ▸ hz).2
        rcases hzx.eq_or_lt with h' | h'
        · exact h (h' ▸ hzr')
        · exact hl ⟨z, Finset.mem_filter.mpr ⟨hzr', h'⟩⟩
      exact Or.inl ((hs.trans (hleft y (min_le_right x leftEnd))) ▸ hx)
  · rintro (hl | hr | ⟨x, _, hx⟩)
    · exact ⟨leftEnd, (hleft leftEnd le_rfl).symm ▸ hl⟩
    · exact ⟨rightEnd, (hright rightEnd le_rfl).symm ▸ hr⟩
    · exact ⟨x, hx⟩

/-- Coefficients of the degree-two Lagrange indicator for one of the three
signs, in increasing degree order. -/
def indicatorCoeff : SignType → Fin 3 → ℚ
  | .zero => ![1, 0, -1]
  | .neg => ![0, -1 / 2, 1 / 2]
  | .pos => ![0, 1 / 2, 1 / 2]

private theorem sum_indicatorCoeff (target actual : SignType) :
    (∑ j : Fin 3, indicatorCoeff target j * (actual : ℚ) ^ j.val) =
      if actual = target then 1 else 0 := by
  cases target <;> cases actual <;>
    norm_num [Fin.sum_univ_three, indicatorCoeff, SignType.cast, Matrix.cons_val_two]
  -- The Lean 4.37 norm_num closes all nine cases above.

/-- The sign-power sum of a finite sample, with exponent zero also allowed
at a zero argument. These are the data supplied by Tarski queries. -/
def signPowerSum {α ι : Type*} [Fintype ι] (sample : Finset α) (value : α → ι → SignType)
    (powers : ι → Fin 3) : ℚ :=
  ∑ x ∈ sample, ∏ i, (value x i : ℚ) ^ (powers i).val

/-- The number of occurrences of a sign vector is the indicated rational
linear combination of sign-power sums. The formula explicitly inverts the
tensor product evaluation matrix, so it also covers an empty index type. -/
theorem count_signs_eq {α ι : Type*} [Fintype ι] [DecidableEq ι] (sample : Finset α)
    (value : α → ι → SignType) (target : ι → SignType) :
    ((sample.filter (fun x => value x = target)).card : ℚ) =
      ∑ powers : ι → Fin 3,
        (∏ i, indicatorCoeff (target i) (powers i)) * signPowerSum sample value powers := by
  classical
  have hind (x : α) :
      (∏ i, ∑ j : Fin 3, indicatorCoeff (target i) j * (value x i : ℚ) ^ j.val) =
        if value x = target then 1 else 0 := by
    simp only [sum_indicatorCoeff]
    by_cases h : value x = target
    · simp [h]
    · rw [if_neg h]
      have hn : ∃ i, value x i ≠ target i := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨i, hi⟩ := hn
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  calc
    _ = ∑ x ∈ sample, if value x = target then (1 : ℚ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ sample, ∏ i, ∑ j : Fin 3, indicatorCoeff (target i) j * (value x i : ℚ) ^ j.val :=
      Finset.sum_congr rfl fun x _ => (hind x).symm
    _ = _ := by
      simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      simp only [signPowerSum, Finset.mul_sum]

/-- The Tarski query is the sum of the signs of a test polynomial at
the distinct roots in the sample. -/
def tarskiQuery (sample : Finset ℝ) (q : ℝ[X]) : ℚ :=
  ∑ x ∈ sample, (SignType.sign (q.eval x) : ℚ)

theorem tarskiQuery_prod_powers_eq {ι : Type*} [Fintype ι] (p : ι → ℝ[X])
    (sample : Finset ℝ) (powers : ι → Fin 3) :
    tarskiQuery sample (∏ i, p i ^ (powers i).val) =
      signPowerSum sample (signs p) powers := by
  apply Finset.sum_congr rfl
  intro x _
  simp only [eval_prod, eval_pow]
  change (SignType.castHom : SignType →*₀ ℚ)
    ((signHom : ℝ →*₀ SignType) (∏ i, (p i).eval x ^ (powers i).val)) = _
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (show (SignType.sign ((p i).eval x ^ (powers i).val) : ℚ) = _ by
    simp only [sign_pow, SignType.coe_pow, signs])

/-- Sign feasibility reduces to the two explicit end tests and the
positivity of a rational combination of Tarski queries at the test roots. -/
theorem exists_satisfying_iff_queries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ[X]) (accepts : (ι → SignType) → Prop) :
    (∃ x, accepts (signs p x)) ↔
      accepts (endSigns p false) ∨ accepts (endSigns p true) ∨
        ∃ target, accepts target ∧
          0 < ∑ powers : ι → Fin 3, (∏ i, indicatorCoeff (target i) (powers i)) *
            tarskiQuery (testRoots p) (∏ i, p i ^ (powers i).val) := by
  classical
  rw [exists_satisfying_iff]
  refine or_congr_right (or_congr_right ?_)
  have hcount (target : ι → SignType) :
      ((testRoots p).filter (fun x => signs p x = target)).Nonempty ↔
        0 < ∑ powers : ι → Fin 3, (∏ i, indicatorCoeff (target i) (powers i)) *
          tarskiQuery (testRoots p) (∏ i, p i ^ (powers i).val) := by
    simp_rw [tarskiQuery_prod_powers_eq, ← count_signs_eq]
    exact Finset.card_pos.symm.trans (by exact_mod_cast Iff.rfl)
  constructor
  · rintro ⟨x, hx, ha⟩
    exact ⟨signs p x, ha, (hcount _).mp ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
  · rintro ⟨target, ha, hb⟩
    obtain ⟨x, hx⟩ := (hcount target).mpr hb
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    exact ⟨x, hx, he.symm ▸ ha⟩

end

#print axioms MAIS.PolynomialSigns.eventually_endSigns_left
#print axioms MAIS.PolynomialSigns.eventually_endSigns_right
#print axioms MAIS.PolynomialSigns.exists_satisfying_iff
#print axioms MAIS.PolynomialSigns.count_signs_eq
#print axioms MAIS.PolynomialSigns.tarskiQuery_prod_powers_eq
#print axioms MAIS.PolynomialSigns.exists_satisfying_iff_queries

end MAIS.PolynomialSigns
