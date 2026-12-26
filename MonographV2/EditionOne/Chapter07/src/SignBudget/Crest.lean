module

public import SignBudget.Critical
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section

set_option autoImplicit false
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget.Pencil
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient of the j-th power of y after substituting s*y
into the characteristic polynomial, still polynomial in s. -/
def crestRow (A : Matrix ι ι ℝ[X]) (j : ℕ) : ℝ[X] :=
  A.charpoly.coeff j * X ^ j

/-- Largest power of s among all rows. -/
def crestHeight (A : Matrix ι ι ℝ[X]) : ℕ :=
  (Finset.range (Fintype.card ι + 1)).sup fun j => (crestRow A j).natDegree

/-- Coefficient of the largest power of s, regarded as a polynomial in y. -/
def crest (A : Matrix ι ι ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (Fintype.card ι + 1),
    monomial j ((crestRow A j).coeff (crestHeight A))

theorem crestRow_top (A : Matrix ι ι ℝ[X]) :
    crestRow A (Fintype.card ι) = (X : ℝ[X]) ^ Fintype.card ι := by
  have h := A.charpoly_monic.coeff_natDegree
  rw [A.charpoly_natDegree_eq_dim] at h
  rw [crestRow, h, one_mul]

theorem crestRow_degree_le (A : Matrix ι ι ℝ[X]) {j : ℕ}
    (hj : j ∈ Finset.range (Fintype.card ι + 1)) :
    (crestRow A j).natDegree ≤ crestHeight A :=
  Finset.le_sup (f := fun i => (crestRow A i).natDegree) hj

theorem card_le_crestHeight (A : Matrix ι ι ℝ[X]) : Fintype.card ι ≤ crestHeight A := by
  have h := crestRow_degree_le A (Finset.mem_range.mpr (Nat.lt_succ_self (Fintype.card ι)))
  simpa only [crestRow_top, natDegree_X_pow] using h

theorem coeff_crest (A : Matrix ι ι ℝ[X]) {j : ℕ}
    (hj : j ∈ Finset.range (Fintype.card ι + 1)) :
    (crest A).coeff j = (crestRow A j).coeff (crestHeight A) := by
  rw [crest, finsetSum_coeff, Finset.sum_eq_single_of_mem j hj, coeff_monomial_same]
  intro i _ hij
  rw [coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hij)]

theorem crest_natDegree_le (A : Matrix ι ι ℝ[X]) :
    (crest A).natDegree ≤ Fintype.card ι := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem crest_ne_zero (A : Matrix ι ι ℝ[X]) : crest A ≠ 0 := by
  let n := Fintype.card ι
  have hn : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hex : ∃ j ∈ Finset.range (n+1), crestHeight A = (crestRow A j).natDegree ∧
      crestRow A j ≠ 0 := by
    by_cases h : crestHeight A = 0
    · refine ⟨n, hn, ?_, ?_⟩
      · rw [crestRow_top, natDegree_X_pow, h]
        exact Nat.eq_zero_of_le_zero ((card_le_crestHeight A).trans h.le) |>.symm
      · rw [crestRow_top]
        exact pow_ne_zero _ X_ne_zero
    · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup _ ⟨n, hn⟩
        (fun i => (crestRow A i).natDegree)
      refine ⟨j, hj, he, fun hz => h ?_⟩
      change crestHeight A = (crestRow A j).natDegree at he
      simpa only [hz, natDegree_zero] using he
  obtain ⟨j, hj, he, hne⟩ := hex
  intro hzero
  have hc := coeff_crest A hj
  rw [hzero, coeff_zero, he] at hc
  exact (leadingCoeff_ne_zero.mpr hne) hc.symm

theorem eval_crest (A : Matrix ι ι ℝ[X]) (u : ℝ) :
    (crest A).eval u =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (crestRow A j).coeff (crestHeight A) * u ^ j := by
  simp only [crest, eval_finsetSum, eval_monomial]

theorem eval_charpoly_scaled (A : Matrix ι ι ℝ[X]) (s y : ℝ) :
    ((A.map (Polynomial.eval s)).charpoly).eval (s * y) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1), (crestRow A j).eval s * y ^ j := by
  let M := A.map (Polynomial.eval s)
  have hs := M.charpoly.as_sum_range' (Fintype.card ι + 1) (by simp)
  change M.charpoly.eval (s*y) = _
  rw [hs, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  have hc : M.charpoly.coeff j = (A.charpoly.coeff j).eval s := by
    change (A.map ⇑(evalRingHom s)).charpoly.coeff j = _
    rw [Matrix.charpoly_map, coeff_map]
    rfl
  rw [eval_monomial, hc, crestRow, eval_mul, eval_X_pow, mul_pow, mul_assoc]

theorem tendsto_eval_div_crest_power (p : ℝ[X]) {h : ℕ} (hp : p.natDegree ≤ h) :
    Tendsto (fun s : ℝ => p.eval s / s ^ h) atTop (𝓝 (p.coeff h)) := by
  by_cases hzero : p = 0
  · simp [hzero]
  rcases hp.eq_or_lt with he | hl
  · have hdeg : p.degree = (X ^ h : ℝ[X]).degree := by
      rw [degree_eq_natDegree hzero, he, degree_X_pow]
    rw [← he]
    change Tendsto _ atTop (𝓝 p.leadingCoeff)
    rw [he]
    simpa only [eval_X_pow, leadingCoeff_X_pow, div_one] using
      (div_tendsto_atTop_leadingCoeff_div_of_degree_eq hdeg)
  · have hdeg : p.degree < (X ^ h : ℝ[X]).degree := by
      rw [degree_eq_natDegree hzero, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hl
    rw [coeff_eq_zero_of_natDegree_lt hl]
    simpa only [eval_X_pow] using (div_tendsto_atTop_zero_of_degree_lt hdeg)

/-- Along every convergent real branch the scaled characteristic
polynomial tends to the crest at the limit. -/
theorem tendsto_charpoly_div_crest (A : Matrix ι ι ℝ[X]) {f : ℝ → ℝ} {u : ℝ}
    (hf : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun s : ℝ =>
      ((A.map (Polynomial.eval s)).charpoly).eval (s * f s) / s ^ crestHeight A)
      atTop (𝓝 ((crest A).eval u)) := by
  rw [eval_crest]
  simp only [eval_charpoly_scaled, Finset.sum_div, mul_div_right_comm]
  apply tendsto_finsetSum
  intro j hj
  exact (tendsto_eval_div_crest_power (crestRow A j) (crestRow_degree_le A hj)).mul (hf.pow j)

/-- The limiting value of any asymptotic family of scaled real eigenvalues
is a root of the explicit nonzero polynomial crest A. -/
theorem eval_crest_eq_zero_of_eventually (A : Matrix ι ι ℝ[X]) {f : ℝ → ℝ} {u : ℝ}
    (hf : Tendsto f atTop (𝓝 u))
    (hzero : ∀ᶠ s in atTop, ((A.map (Polynomial.eval s)).charpoly).eval (s * f s) = 0) :
    (crest A).eval u = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (tendsto_charpoly_div_crest A hf) tendsto_const_nhds
  filter_upwards [hzero] with s hs
  rw [hs, zero_div]

theorem eval_crest_eq_zero (A : Matrix ι ι ℝ[X]) {f : ℝ → ℝ} {u : ℝ}
    (hf : Tendsto f atTop (𝓝 u))
    (hzero : ∀ s > (0 : ℝ), ((A.map (Polynomial.eval s)).charpoly).eval (s * f s) = 0) :
    (crest A).eval u = 0 :=
  eval_crest_eq_zero_of_eventually A hf
    ((eventually_gt_atTop (0 : ℝ)).mono hzero)

end SignBudget.Pencil
