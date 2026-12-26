module

public import Ch6Upper.CubicLineCert6
public import Ch6Upper.CubicLineCert7
public import Ch6Upper.CubicLineCert8
public import Ch6Upper.TypicalCostActual
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Cubic-Line Real-Analytic Tails, Compact Reduction & Projections (`CUBIC-LINE.md`, Prop. 6.6, pp. 125–126)

Combines the certified `2^224` ball inverse theorems `cubic6_analytic_inverse`,
`cubic7_analytic_inverse`, and `cubic8_analytic_inverse` (all with common target radius `2^-31`)
to prove:
1. Signed odd `(r - 3)`-rd root rescaling and Eq. (7) sufficient condition for exact
   `m`-multiplication representation at `(m, r) ∈ {(6, 32), (7, 44), (8, 56)}`, with real-analytic
   program selection on both positive and negative tails.
2. Theorem 1 (general degree-`r` polynomials, no genericity assumptions): fixing all coefficients
   except `X^3`, both sufficiently large positive and sufficiently large negative values of the
   `X^3` coefficient are attainable with `m` multiplications via real-analytic tails.
3. Nonempty open sets `interior (TypicalCost.E m r)` for `(m, r) ∈ {(6, 32), (7, 44), (8, 56)}`.
4. Compact-set reduction Eq. (8): `H(a) = 1`, `|y_3| ≤ 2^(31*(r-3)/2)` is compact and controls
   same-degree density in the centered monic slice.
5. Explicit algebraic projections `8 → 7` (Eq. (5)) and `7 → 6` (Eq. (6)) with explicit sections.
-/

@[expose] public section

namespace Ch6Upper.CubicLine

open Polynomial MultiplicationBudget Set
open scoped Topology
open Ch6Upper.Dyadic224

noncomputable section

/-- Common certified target radius `2^-31` for `(m, r) ∈ {(6, 32), (7, 44), (8, 56)}`. -/
def rhoCubic : ℝ := (2 : ℝ) ^ (-31 : ℤ)

lemma rhoCubic_pos : 0 < rhoCubic := by unfold rhoCubic; positivity
lemma rhoC6_eq : rhoC6 = rhoCubic := rfl
lemma rhoC7_eq : rhoC7 = rhoCubic := rfl
lemma rhoC8_eq : rhoC8 = rhoCubic := rfl

private lemma analyticAt_vecN_of_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → VecN n} {x : E}
    (hf : ∀ i : Fin n, AnalyticAt ℝ (fun w => f w i) x) :
    AnalyticAt ℝ f x := by
  have heq : f = fun w => ∑ i : Fin n, (f w i) • (Pi.single i (1 : ℝ) : VecN n) := by
    funext w; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ => (hf i).smul analyticAt_const

private lemma coeff_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-! ### 1. Affine Composition & Scaling Invariance of `MultiplicationBudget.Computes` -/

private lemma computes_mono {V W : Space ℝ} {m : ℕ} {p : ℝ[X]}
    (hVW : V ≤ W) (h : Computes V m p) : Computes W m p := by
  induction h generalizing W with
  | finish hp => exact Computes.finish (hVW hp)
  | gate hf hg _ ih => exact Computes.gate (hVW hf) (hVW hg) (ih (sup_le_sup_right hVW _))

private lemma computes_smul {V : Space ℝ} {m : ℕ} {p : ℝ[X]} (c : ℝ)
    (h : Computes V m p) : Computes V m (c • p) := by
  induction h with
  | @finish V p hp => exact Computes.finish (V.smul_mem c hp)
  | gate hf hg _ ih => exact Computes.gate hf hg ih

private lemma computes_comp_poly {q : ℝ[X]} {V : Space ℝ} {m : ℕ} {p : ℝ[X]}
    (h : Computes V m p) :
    Computes (V.map (Polynomial.aeval q).toLinearMap) m (p.comp q) := by
  induction h with
  | finish hp =>
    refine Computes.finish ⟨_, hp, ?_⟩
    simp only [AlgHom.toLinearMap_apply, Polynomial.aeval_def, Polynomial.comp]
    rfl
  | @gate V m p f g hf hg _ ih =>
    have hf' : (Polynomial.aeval q) f ∈ V.map (Polynomial.aeval q).toLinearMap := ⟨f, hf, rfl⟩
    have hg' : (Polynomial.aeval q) g ∈ V.map (Polynomial.aeval q).toLinearMap := ⟨g, hg, rfl⟩
    refine Computes.gate hf' hg' ?_
    have hsup : (V ⊔ Submodule.span ℝ {f * g}).map (Polynomial.aeval q).toLinearMap ≤
        V.map (Polynomial.aeval q).toLinearMap ⊔
          Submodule.span ℝ {(Polynomial.aeval q) f * (Polynomial.aeval q) g} := by
      rw [Submodule.map_sup, Submodule.map_span]
      refine sup_le_sup_left ?_ _
      rw [Set.image_singleton, AlgHom.toLinearMap_apply, map_mul]
    exact computes_mono hsup ih

/-- Scaling and affine variable substitution preserve `MultiplicationBudget.Computes`. -/
theorem computes_affine_comp {c s t : ℝ} {m : ℕ} {p : ℝ[X]}
    (h : Computes (inputs ℝ) m p) :
    Computes (inputs ℝ) m (C c * p.comp (C s * X + C t)) := by
  let q : ℝ[X] := C s * X + C t
  have h1in : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have hXin : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have hmap : (inputs ℝ).map (Polynomial.aeval q).toLinearMap ≤ inputs ℝ := by
    rw [inputs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [AlgHom.toLinearMap_apply, map_one]; exact h1in
    · simp only [AlgHom.toLinearMap_apply, aeval_X]
      have hq : q = s • (X : ℝ[X]) + t • (1 : ℝ[X]) := by
        dsimp only [q]
        rw [Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
      rw [hq]
      exact (inputs ℝ).add_mem ((inputs ℝ).smul_mem s hXin) ((inputs ℝ).smul_mem t h1in)
  have hcomp := computes_mono hmap (computes_comp_poly (q := q) h)
  have hsmul : C c * p.comp q = c • p.comp q := by rw [Algebra.smul_def]; rfl
  rw [hsmul]
  exact computes_smul c hcomp

/-! ### 2. Signed Odd Root `signedOddRoot` -/

/-- Real signed `k`-th root for odd `k` (preserving sign on both positive and negative rays). -/
def signedOddRoot (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / k) else -((-x) ^ ((1 : ℝ) / k))

lemma signedOddRoot_pos {k : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < signedOddRoot k x := by
  unfold signedOddRoot
  simp only [hx.le, ite_true]
  exact Real.rpow_pos_of_pos hx _

lemma signedOddRoot_neg {k : ℕ} {x : ℝ} (hx : x < 0) :
    signedOddRoot k x < 0 := by
  unfold signedOddRoot
  simp only [not_le.mpr hx, ite_false]
  have : 0 < (-x) ^ ((1 : ℝ) / k) := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
  linarith

lemma signedOddRoot_ne_zero {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    signedOddRoot k x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (signedOddRoot_neg h).ne
  · exact (signedOddRoot_pos h).ne'

lemma abs_signedOddRoot {k : ℕ} (x : ℝ) :
    |signedOddRoot k x| = |x| ^ ((1 : ℝ) / k) := by
  unfold signedOddRoot
  by_cases hx : 0 ≤ x
  · simp only [hx, ite_true, abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg hx]
  · have hlt : x < 0 := not_le.mp hx
    simp only [hx, ite_false, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hlt.le) _), abs_of_neg hlt]

lemma signedOddRoot_pow {k : ℕ} (hk : Odd k) (x : ℝ) :
    (signedOddRoot k x) ^ k = x := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hk
    exact Nat.cast_ne_zero.mpr this
  unfold signedOddRoot
  by_cases hx : 0 ≤ x
  · simp only [hx, ite_true]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hk0, Real.rpow_one]
  · have hlt : x < 0 := not_le.mp hx
    have hneg : 0 ≤ -x := neg_nonneg.mpr hlt.le
    simp only [hx, ite_false]
    rw [hk.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hneg,
      one_div_mul_cancel hk0, Real.rpow_one, neg_neg]

lemma signedOddRoot_analyticAt {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    AnalyticAt ℝ (signedOddRoot k) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : signedOddRoot k =ᶠ[𝓝 x] fun t => -Real.exp (Real.log (-t) * ((1 : ℝ) / k)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      unfold signedOddRoot
      simp only [not_le.mpr ht, ite_false, Real.rpow_def_of_pos (neg_pos.mpr ht)]
    have han : AnalyticAt ℝ (fun t : ℝ => -Real.exp (Real.log (-t) * ((1 : ℝ) / k))) x :=
      (((analyticAt_id.neg.log (neg_pos.mpr hlt)).mul analyticAt_const).rexp.neg)
    exact han.congr hev.symm
  · have hev : signedOddRoot k =ᶠ[𝓝 x] fun t => Real.exp (Real.log t * ((1 : ℝ) / k)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      unfold signedOddRoot
      simp only [ht.le, ite_true, Real.rpow_def_of_pos ht]
    have han : AnalyticAt ℝ (fun t : ℝ => Real.exp (Real.log t * ((1 : ℝ) / k))) x :=
      ((analyticAt_id.log hgt).mul analyticAt_const).rexp
    exact han.congr hev.symm

/-! ### 3. Generic Centered-Monic Tail, General Cubic-Line & Compact Reduction Engine -/

/-- Centered monic polynomial `X^r + ∑_{i < r-1} y_i X^i`. -/
def centeredMonicPoly (r : ℕ) (y : VecN (r - 1)) : ℝ[X] :=
  X ^ r + ∑ i : Fin (r - 1), C (y i) * X ^ i.val

lemma centeredMonicPoly_coeff_lt {r : ℕ} (y : VecN (r - 1)) {k : ℕ} (hk : k < r - 1) :
    (centeredMonicPoly r y).coeff k = y ⟨k, hk⟩ := by
  unfold centeredMonicPoly
  rw [coeff_add, coeff_X_pow, show (if k = r then (1 : ℝ) else 0) = 0 by simp [show k ≠ r by omega],
    zero_add, coeff_finset_sum_eq]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro i _ hik
    have hne : k ≠ i.val := fun h => hik (Fin.ext h.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma centeredMonicPoly_coeff_pred {r : ℕ} (hr : 1 ≤ r) (y : VecN (r - 1)) :
    (centeredMonicPoly r y).coeff (r - 1) = 0 := by
  unfold centeredMonicPoly
  rw [coeff_add, coeff_X_pow, show (if r - 1 = r then (1 : ℝ) else 0) = 0 by simp [show r - 1 ≠ r by omega],
    zero_add, coeff_finset_sum_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : r - 1 ≠ i.val := by omega
  simp [coeff_C_mul, coeff_X_pow, hne]

lemma centeredMonicPoly_coeff_top {r : ℕ} (y : VecN (r - 1)) :
    (centeredMonicPoly r y).coeff r = 1 := by
  unfold centeredMonicPoly
  rw [coeff_add, coeff_X_pow, coeff_finset_sum_eq]; simp only [ite_true]
  have h0 : ∑ i : Fin (r - 1), (C (y i) * X ^ i.val).coeff r = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : r ≠ i.val := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]
  rw [h0, add_zero]

lemma centeredMonicPoly_natDegree {r : ℕ} (y : VecN (r - 1)) :
    (centeredMonicPoly r y).natDegree = r := by
  apply le_antisymm
  · unfold centeredMonicPoly
    refine natDegree_add_le_of_degree_le (by simp) ?_
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le r, fun i _ => ?_⟩
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  · exact le_natDegree_of_ne_zero (by rw [centeredMonicPoly_coeff_top]; exact one_ne_zero)

/-- Dilated centered-monic target coordinates after rescaling `X ↦ s X` with `s = signedOddRoot (r - 3) (y 3)`. -/
def scaledCubicTarget (r : ℕ) (hr : 4 < r) (y : VecN (r - 1)) : VecN (r - 1) :=
  fun i =>
    let s := signedOddRoot (r - 3) (y ⟨3, by omega⟩)
    y i * s ^ (i.val : ℤ) / s ^ (r : ℤ) - (if i.val = 3 then 1 else 0)

lemma scaledCubicTarget_bound {r : ℕ} (hr : 4 < r) (hodd : Odd (r - 3))
    {y : VecN (r - 1)} (hy3 : y ⟨3, by omega⟩ ≠ 0)
    (heq7 : ∀ i : Fin (r - 1), i.val ≠ 3 →
      |y i| ≤ rhoCubic * |y ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ))) :
    ∀ i : Fin (r - 1), |scaledCubicTarget r hr y i| ≤ rhoCubic := by
  intro i
  dsimp only [scaledCubicTarget]
  set s := signedOddRoot (r - 3) (y ⟨3, by omega⟩)
  have hs0 : s ≠ 0 := signedOddRoot_ne_zero hy3
  by_cases hi3 : i.val = 3
  · have hi_eq : i = ⟨3, by omega⟩ := Fin.ext hi3
    rw [hi_eq]
    simp only [ite_true]
    have hpow : s ^ r = y ⟨3, by omega⟩ * s ^ 3 := by
      have hsr : s ^ (r - 3) = y ⟨3, by omega⟩ := signedOddRoot_pow hodd _
      have hr3 : (r - 3) + 3 = r := by omega
      calc s ^ r = s ^ ((r - 3) + 3) := by rw [hr3]
        _ = s ^ (r - 3) * s ^ 3 := pow_add s (r - 3) 3
        _ = y ⟨3, by omega⟩ * s ^ 3 := by rw [hsr]
    rw [zpow_natCast, zpow_natCast, hpow, div_self (mul_ne_zero hy3 (pow_ne_zero 3 hs0)), sub_self, abs_zero]
    exact rhoCubic_pos.le
  · simp only [hi3, ite_false, sub_zero]
    have hri : i.val < r := by omega
    have hdiv : y i * s ^ (i.val : ℤ) / s ^ (r : ℤ) = y i / s ^ (r - i.val) := by
      rw [zpow_natCast, zpow_natCast]
      have hsp : s ^ r = s ^ (r - i.val) * s ^ i.val := by
        rw [← pow_add, Nat.sub_add_cancel hri.le]
      rw [hsp]
      have hsi : s ^ i.val ≠ 0 := pow_ne_zero _ hs0
      field_simp [hsi, pow_ne_zero (r - i.val) hs0]
    rw [hdiv, abs_div, abs_pow, abs_signedOddRoot]
    have hpow_r : (|y ⟨3, by omega⟩| ^ ((1 : ℝ) / ((r - 3 : ℕ) : ℝ))) ^ (r - i.val) =
        |y ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_eq_div]
    rw [hpow_r]
    have hpos : 0 < |y ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hy3) _
    exact (div_le_iff₀ hpos).mpr (heq7 i hi3)

lemma scaledCubicTarget_analyticAt {r : ℕ} (hr : 4 < r) {y : VecN (r - 1)}
    (hy3 : y ⟨3, by omega⟩ ≠ 0) :
    AnalyticAt ℝ (scaledCubicTarget r hr) y := by
  refine analyticAt_vecN_of_coord fun i => ?_
  have hc : ∀ j : Fin (r - 1), AnalyticAt ℝ (fun v : VecN (r - 1) => v j) y :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r - 1) => ℝ) j).analyticAt y
  have hs_an : AnalyticAt ℝ (fun v : VecN (r - 1) => signedOddRoot (r - 3) (v ⟨3, by omega⟩)) y :=
    AnalyticAt.comp (g := signedOddRoot (r - 3)) (f := fun v : VecN (r - 1) => v ⟨3, by omega⟩)
      (signedOddRoot_analyticAt hy3) (hc ⟨3, by omega⟩)
  have hs0 : signedOddRoot (r - 3) (y ⟨3, by omega⟩) ≠ 0 := signedOddRoot_ne_zero hy3
  have hnum : AnalyticAt ℝ (fun v : VecN (r - 1) => v i * (signedOddRoot (r - 3) (v ⟨3, by omega⟩)) ^ i.val) y :=
    (hc i).mul (hs_an.pow i.val)
  have hden : AnalyticAt ℝ (fun v : VecN (r - 1) => (signedOddRoot (r - 3) (v ⟨3, by omega⟩)) ^ r) y :=
    hs_an.pow r
  have hdiv : AnalyticAt ℝ (fun v : VecN (r - 1) =>
      v i * (signedOddRoot (r - 3) (v ⟨3, by omega⟩)) ^ i.val /
        (signedOddRoot (r - 3) (v ⟨3, by omega⟩)) ^ r - (if i.val = 3 then 1 else 0)) y :=
    (hnum.div hden (pow_ne_zero r hs0)).sub analyticAt_const
  simpa only [scaledCubicTarget, zpow_natCast] using hdiv

private lemma comp_C_mul_X_coeff (P : ℝ[X]) (s : ℝ) (k : ℕ) :
    (P.comp (C s * X)).coeff k = P.coeff k * s ^ k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum_eq]
  have hterm : ∀ i ∈ P.support, (C (P.coeff i) * (C s * X) ^ i).coeff k =
      if k = i then P.coeff i * s ^ i else 0 := by
    intro i _
    rw [mul_pow, ← C_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases hki : k = i <;> simp [hki]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Ne.symm hik]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hk, zero_mul]
    intro i hi
    have hne : k ≠ i := fun h => hk (h ▸ hi)
    simp [hne]

/-- Helper: `(P.comp (X + C t)).coeff (r - 1) = P.coeff (r - 1) + r * P.coeff r * t` for `natDegree = r`. -/
private lemma comp_X_add_C_coeff_pred {r : ℕ} (hr : 1 ≤ r) (P : ℝ[X]) (hdeg : P.natDegree = r) (t : ℝ) :
    (P.comp (X + C t)).coeff (r - 1) = P.coeff (r - 1) + (r : ℝ) * P.coeff r * t := by
  have hlead : P.coeff r ≠ 0 := by
    rw [← hdeg]; exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, natDegree_zero] at hdeg; omega)
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum_eq]
  have hterm : ∀ k ∈ P.support, (C (P.coeff k) * (X + C t) ^ k).coeff (r - 1) =
      if k = r then P.coeff r * (r : ℝ) * t else if k = r - 1 then P.coeff (r - 1) else 0 := by
    intro k hk
    have hkr : k ≤ r := hdeg ▸ le_natDegree_of_mem_supp k hk
    rw [coeff_C_mul, add_pow, coeff_finset_sum_eq]
    by_cases hkeq : k = r
    · subst k
      simp only [ite_true]
      rw [Finset.sum_eq_single (r - 1)]
      · simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, ite_true]
        have hchoose : (Nat.choose r (r - 1) : ℝ) = (r : ℝ) := by
          rw [Nat.choose_symm (by omega), Nat.choose_one_right]
        rw [show r - (r - 1) = 1 by omega, pow_one, hchoose]; ring
      · intro j _ hne
        simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, show r - 1 ≠ j from Ne.symm hne, ite_false, zero_mul]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · simp only [hkeq, ite_false]
      by_cases hk1 : k = r - 1
      · subst k
        simp only [ite_true]
        rw [Finset.sum_eq_single (r - 1)]
        · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, coeff_X_pow, ite_true]
        · intro j _ hne
          simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, show r - 1 ≠ j from Ne.symm hne, ite_false, zero_mul]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · simp only [hk1, ite_false]
        have h0 : ∑ j ∈ Finset.range (k + 1), (X ^ j * C t ^ (k - j) * (k.choose j : ℝ[X])).coeff (r - 1) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < r - 1 := by have := Finset.mem_range.mp hj; omega
          simp only [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, show r - 1 ≠ j by omega, ite_false, zero_mul]
        rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ k ∈ P.support, (if k = r then P.coeff r * (r : ℝ) * t else if k = r - 1 then P.coeff (r - 1) else 0) =
      (∑ k ∈ P.support, if k = r then P.coeff r * (r : ℝ) * t else 0) +
      (∑ k ∈ P.support, if k = r - 1 then P.coeff (r - 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = r
    · subst k; simp [show r ≠ r - 1 by omega]
    · by_cases h2 : k = r - 1 <;> simp [h1, h2, show r - 1 ≠ r by omega]
  rw [hsplit]
  have hsr : r ∈ P.support := Polynomial.mem_support_iff.mpr hlead
  have hs1 : ∑ k ∈ P.support, (if k = r then P.coeff r * (r : ℝ) * t else 0) = P.coeff r * (r : ℝ) * t := by simp [hsr]
  have hs2 : ∑ k ∈ P.support, (if k = r - 1 then P.coeff (r - 1) else 0) = P.coeff (r - 1) := by
    by_cases hmem : r - 1 ∈ P.support
    · simp [hmem]
    · simp [Polynomial.notMem_support_iff.mp hmem]
  rw [hs1, hs2]; ring

/-- Master Eq. (7) centered-monic tail theorem from any certified chart on `‖y‖_∞ ≤ 2^-31`. -/
theorem centered_monic_tail_of_chart {m r : ℕ} (hr : 4 < r) (hodd : Odd (r - 3))
    (poly : VecN (r - 1) → ℝ[X]) (map : VecN (r - 1) → VecN (r - 1))
    (hmap_def : ∀ z i, map z i = (poly z).coeff i.val - (if i.val = 3 then 1 else 0))
    (hcentered : ∀ z, (poly z).natDegree ≤ r ∧ (poly z).coeff r = 1 ∧ (poly z).coeff (r - 1) = 0)
    (ψ : VecN (r - 1) → VecN (r - 1))
    (hψ : ∀ y : VecN (r - 1), (∀ i, |y i| ≤ rhoCubic) →
      map (ψ y) = y ∧ AnalyticAt ℝ ψ y ∧ Computes (inputs ℝ) m (poly (ψ y))) :
    ∃ zTail : VecN (r - 1) → VecN (r - 1),
      ∀ y : VecN (r - 1), y ⟨3, by omega⟩ ≠ 0 →
        (∀ i : Fin (r - 1), i.val ≠ 3 →
          |y i| ≤ rhoCubic * |y ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ))) →
        AnalyticAt ℝ zTail y ∧
        C ((signedOddRoot (r - 3) (y ⟨3, by omega⟩)) ^ r) *
          (poly (zTail y)).comp (C ((signedOddRoot (r - 3) (y ⟨3, by omega⟩))⁻¹) * X) =
          centeredMonicPoly r y ∧
        Computes (inputs ℝ) m (centeredMonicPoly r y) := by
  refine ⟨fun y => ψ (scaledCubicTarget r hr y), fun y hy3 heq7 => ?_⟩
  have hbd := scaledCubicTarget_bound hr hodd hy3 heq7
  obtain ⟨hmap, hψ_an, hcomp⟩ := hψ (scaledCubicTarget r hr y) hbd
  set s := signedOddRoot (r - 3) (y ⟨3, by omega⟩)
  have hs0 : s ≠ 0 := signedOddRoot_ne_zero hy3
  have hpoly_eq : C (s ^ r) * (poly (ψ (scaledCubicTarget r hr y))).comp (C s⁻¹ * X) =
      centeredMonicPoly r y := by
    ext k
    rw [coeff_C_mul, comp_C_mul_X_coeff]
    by_cases hk : k < r - 1
    · rw [centeredMonicPoly_coeff_lt y hk]
      have hmk := congrFun hmap ⟨k, hk⟩
      rw [hmap_def] at hmk
      dsimp only [scaledCubicTarget] at hmk
      have hpc : (poly (ψ (scaledCubicTarget r hr y))).coeff k =
          y ⟨k, hk⟩ * s ^ (k : ℤ) / s ^ (r : ℤ) := by linarith
      rw [hpc, zpow_natCast, zpow_natCast, inv_pow]
      have hsr : s ^ r ≠ 0 := pow_ne_zero r hs0
      have hsk : s ^ k ≠ 0 := pow_ne_zero k hs0
      field_simp [hsr, hsk]
    · by_cases hk1 : k = r - 1
      · subst hk1
        rw [centeredMonicPoly_coeff_pred (by omega) y, (hcentered _).2.2]
        ring
      · by_cases hk2 : k = r
        · subst k
          rw [centeredMonicPoly_coeff_top y, (hcentered _).2.1, one_mul, inv_pow]
          exact mul_inv_cancel₀ (pow_ne_zero r hs0)
        · have hgt : r < k := by omega
          have h1 : (poly (ψ (scaledCubicTarget r hr y))).coeff k = 0 :=
            coeff_eq_zero_of_natDegree_lt ((hcentered _).1.trans_lt hgt)
          have h2 : (centeredMonicPoly r y).coeff k = 0 :=
            coeff_eq_zero_of_natDegree_lt ((centeredMonicPoly_natDegree y).symm ▸ hgt)
          rw [h1, h2]; ring
  refine ⟨hψ_an.comp (scaledCubicTarget_analyticAt hr hy3), hpoly_eq, ?_⟩
  rw [← hpoly_eq]
  have h0 : C s⁻¹ * X = C s⁻¹ * X + C 0 := by simp
  rw [h0]
  exact computes_affine_comp hcomp

/-- General degree-`r` polynomial cubic-line Theorem 1 (no genericity assumptions):
fixing every coefficient of `P` except `X^3`, both sufficiently large positive and negative
values of the `X^3` coefficient are attainable with `m` multiplications via real-analytic tails. -/
theorem general_cubic_line_of_chart {m r : ℕ} (hr : 4 < r) (hodd : Odd (r - 3))
    (poly : VecN (r - 1) → ℝ[X]) (map : VecN (r - 1) → VecN (r - 1))
    (hmap_def : ∀ z i, map z i = (poly z).coeff i.val - (if i.val = 3 then 1 else 0))
    (hcentered : ∀ z, (poly z).natDegree ≤ r ∧ (poly z).coeff r = 1 ∧ (poly z).coeff (r - 1) = 0)
    (ψ : VecN (r - 1) → VecN (r - 1))
    (hψ : ∀ y : VecN (r - 1), (∀ i, |y i| ≤ rhoCubic) →
      map (ψ y) = y ∧ AnalyticAt ℝ ψ y ∧ Computes (inputs ℝ) m (poly (ψ y)))
    (P : ℝ[X]) (hdeg : P.natDegree = r) :
    ∃ M : ℝ, 0 < M ∧
      ∃ zLine : ℝ → VecN (r - 1),
        ∀ c : ℝ, M ≤ |c| →
          AnalyticAt ℝ zLine c ∧
          Computes (inputs ℝ) m (P + C c * X ^ 3) := by
  have hlead : P.coeff r ≠ 0 := by
    rw [← hdeg]; exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, natDegree_zero] at hdeg; omega)
  let a : ℝ := P.coeff r
  let t : ℝ := -P.coeff (r - 1) / ((r : ℝ) * a)
  let Q : ℝ[X] := C a⁻¹ * P.comp (X + C t)
  have hQ_deg : Q.natDegree ≤ r := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
  have hQ_top : Q.coeff r = 1 := by
    dsimp only [Q]
    rw [coeff_C_mul]
    have h1 : (P.comp (X + C t)).natDegree = r := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
    have h2 : (P.comp (X + C t)).leadingCoeff = P.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
        leadingCoeff_X_add_C, one_pow, mul_one]
    have hcomp_top : (P.comp (X + C t)).coeff r = P.coeff r := by
      calc (P.comp (X + C t)).coeff r
          = (P.comp (X + C t)).coeff (P.comp (X + C t)).natDegree := by rw [h1]
        _ = (P.comp (X + C t)).leadingCoeff := rfl
        _ = P.leadingCoeff := h2
        _ = P.coeff P.natDegree := rfl
        _ = P.coeff r := by rw [hdeg]
    rw [hcomp_top, inv_mul_cancel₀ hlead]
  have hQ_pred : Q.coeff (r - 1) = 0 := by
    dsimp only [Q]
    rw [coeff_C_mul, comp_X_add_C_coeff_pred (by omega) P hdeg t]
    dsimp only [t, a]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hlead, hr0]
    ring
  let yLine : ℝ → VecN (r - 1) := fun c i =>
    Q.coeff i.val + (c / a) * ((X + C t : ℝ[X]) ^ 3).coeff i.val
  have hyLine_an : ∀ c : ℝ, AnalyticAt ℝ yLine c := fun c =>
    analyticAt_vecN_of_coord fun i =>
      analyticAt_const.add ((analyticAt_id.div analyticAt_const hlead).mul analyticAt_const)
  have hyLine_poly : ∀ c : ℝ, centeredMonicPoly r (yLine c) = Q + C (c / a) * (X + C t) ^ 3 := by
    intro c
    ext k
    have h3deg : ((X + C t : ℝ[X]) ^ 3).natDegree ≤ 3 := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    by_cases hk : k < r - 1
    · rw [centeredMonicPoly_coeff_lt _ hk, coeff_add]; dsimp only [yLine, Q]; rw [coeff_C_mul, coeff_C_mul]
    · by_cases hk1 : k = r - 1
      · subst hk1
        rw [centeredMonicPoly_coeff_pred (by omega), coeff_add, hQ_pred, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (h3deg.trans_lt (by omega)), mul_zero, add_zero]
      · by_cases hk2 : k = r
        · subst hk2
          rw [centeredMonicPoly_coeff_top, coeff_add, hQ_top, coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (h3deg.trans_lt (by omega)), mul_zero, add_zero]
        · have hgt : r < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt ((centeredMonicPoly_natDegree _).symm ▸ hgt),
            coeff_add, coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt), coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (h3deg.trans_lt (by omega)), mul_zero, add_zero]
  have hyLine_3 : ∀ c : ℝ, yLine c ⟨3, by omega⟩ = Q.coeff 3 + c / a := fun c => by
    dsimp only [yLine]
    have h3 : ((X + C t : ℝ[X]) ^ 3).coeff 3 = 1 := by
      have hdeg3 : ((X + C t : ℝ[X]) ^ 3).natDegree = 3 := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
      have hlc3 : ((X + C t : ℝ[X]) ^ 3).leadingCoeff = 1 := by
        rw [leadingCoeff_pow, leadingCoeff_X_add_C, one_pow]
      calc ((X + C t : ℝ[X]) ^ 3).coeff 3
          = ((X + C t : ℝ[X]) ^ 3).coeff ((X + C t : ℝ[X]) ^ 3).natDegree := by rw [hdeg3]
        _ = ((X + C t : ℝ[X]) ^ 3).leadingCoeff := rfl
        _ = 1 := hlc3
    rw [h3, mul_one]
  let Bmax : ℝ := 1 + ∑ i : Fin (r - 1), (|Q.coeff i.val| + |((X + C t : ℝ[X]) ^ 3).coeff i.val|)
  have hBmax_pos : 0 < Bmax := by
    dsimp only [Bmax]
    have : 0 ≤ ∑ i : Fin (r - 1), (|Q.coeff i.val| + |((X + C t : ℝ[X]) ^ 3).coeff i.val|) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have h4B_nn : 0 ≤ 4 * Bmax / rhoCubic := div_nonneg (by linarith) rhoCubic_pos.le
  let K : ℝ := max (2 * |Q.coeff 3| + 2) ((8 * Bmax / rhoCubic) ^ (r - 3) + 2)
  let M : ℝ := |a| * K
  have hK_gt : 2 ≤ K := (show 2 ≤ 2 * |Q.coeff 3| + 2 by linarith [abs_nonneg (Q.coeff 3)]).trans (le_max_left _ _)
  have hM_pos : 0 < M := mul_pos (abs_pos.mpr hlead) (by linarith)
  obtain ⟨zTail, hzTail⟩ := centered_monic_tail_of_chart hr hodd poly map hmap_def hcentered ψ hψ
  refine ⟨M, hM_pos, fun c => zTail (yLine c), fun c hc => ?_⟩
  have hca : K ≤ |c / a| := by
    rw [abs_div, le_div_iff₀ (abs_pos.mpr hlead)]
    linarith [hc]
  have hy3_lb : |c / a| / 2 ≤ |yLine c ⟨3, by omega⟩| := by
    rw [hyLine_3]
    have hq3 : |Q.coeff 3| ≤ |c / a| / 2 := by
      have : 2 * |Q.coeff 3| + 2 ≤ K := le_max_left _ _
      linarith
    have htri := abs_sub_abs_le_abs_sub (c / a) (-Q.coeff 3)
    rw [sub_neg_eq_add, abs_neg, add_comm] at htri
    linarith
  have hy3_ge1 : 1 ≤ |yLine c ⟨3, by omega⟩| := by linarith
  have hy3_ne : yLine c ⟨3, by omega⟩ ≠ 0 := abs_pos.mp (by linarith)
  have hbig4 : 4 * Bmax / rhoCubic ≤ |yLine c ⟨3, by omega⟩| ^ ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
    have h1 : (8 * Bmax / rhoCubic) ^ (r - 3) ≤ |c / a| := by
      have : (8 * Bmax / rhoCubic) ^ (r - 3) + 2 ≤ K := le_max_right _ _
      linarith
    have h2 : (4 * Bmax / rhoCubic) ^ (r - 3) ≤ |yLine c ⟨3, by omega⟩| := by
      have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (r - 3) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (r - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : 2 * (4 * Bmax / rhoCubic) ^ (r - 3) ≤ (8 * Bmax / rhoCubic) ^ (r - 3) := by
        have h8 : 8 * Bmax / rhoCubic = 2 * (4 * Bmax / rhoCubic) := by ring
        rw [h8, mul_pow]
        exact mul_le_mul_of_nonneg_right h2pow (pow_nonneg h4B_nn _)
      linarith
    have hr3_pos : (0 : ℝ) < ((r - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : ((4 * Bmax / rhoCubic) ^ (r - 3)) ^ ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) = 4 * Bmax / rhoCubic := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h4B_nn,
        mul_one_div_cancel hr3_pos.ne', Real.rpow_one]
    rw [← h3]
    exact Real.rpow_le_rpow (pow_nonneg h4B_nn _) h2 (by positivity)
  have heq7 : ∀ i : Fin (r - 1), i.val ≠ 3 →
      |yLine c i| ≤ rhoCubic * |yLine c ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
    intro i hi3
    have hcoeff_le : |Q.coeff i.val| + |((X + C t : ℝ[X]) ^ 3).coeff i.val| ≤ Bmax := by
      dsimp only [Bmax]
      have hle := Finset.single_le_sum
        (f := fun j : Fin (r - 1) => |Q.coeff j.val| + |((X + C t : ℝ[X]) ^ 3).coeff j.val|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      linarith
    by_cases hi_gt : 3 < i.val
    · have h30 : ((X + C t : ℝ[X]) ^ 3).coeff i.val = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_pow, natDegree_X_add_C, mul_one]; exact hi_gt
      have hyi : |yLine c i| ≤ 4 * Bmax := by
        dsimp only [yLine]; rw [h30, mul_zero, add_zero]
        linarith [abs_nonneg (((X + C t : ℝ[X]) ^ 3).coeff i.val), hBmax_pos]
      have hexp : ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) ≤ ((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have : 1 ≤ r - i.val := by omega
        exact_mod_cast this
      have hrpow_ge := Real.rpow_le_rpow_of_exponent_le hy3_ge1 hexp
      have hmul := mul_le_mul_of_nonneg_left (hbig4.trans hrpow_ge) rhoCubic_pos.le
      rw [mul_div_cancel₀ _ rhoCubic_pos.ne'] at hmul
      exact hyi.trans hmul
    · have hi_lt : i.val < 3 := by omega
      have hyi : |yLine c i| ≤ 4 * Bmax * |yLine c ⟨3, by omega⟩| := by
        dsimp only [yLine]
        have h1 : |Q.coeff i.val + c / a * ((X + C t : ℝ[X]) ^ 3).coeff i.val| ≤
            |Q.coeff i.val| + |c / a| * |((X + C t : ℝ[X]) ^ 3).coeff i.val| := by
          rw [← abs_mul]; exact abs_add_le _ _
        have h2 : |Q.coeff i.val| + |c / a| * |((X + C t : ℝ[X]) ^ 3).coeff i.val| ≤
            Bmax * (1 + |c / a|) := by
          have ha1 : |Q.coeff i.val| ≤ Bmax := by linarith [abs_nonneg (((X + C t : ℝ[X]) ^ 3).coeff i.val)]
          have ha2 : |((X + C t : ℝ[X]) ^ 3).coeff i.val| ≤ Bmax := by linarith [abs_nonneg (Q.coeff i.val)]
          nlinarith [abs_nonneg (c / a)]
        have h3 : 1 + |c / a| ≤ 2 * |c / a| := by linarith
        nlinarith [hBmax_pos, hy3_lb]
      have hexp : 1 + ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) ≤ ((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ) := by
        have hr3_pos : (0 : ℝ) < ((r - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [one_add_div hr3_pos.ne']
        apply div_le_div_of_nonneg_right _ hr3_pos.le
        have : (r - 3) + 1 ≤ r - i.val := by omega
        exact_mod_cast this
      have hrpow_ge := Real.rpow_le_rpow_of_exponent_le hy3_ge1 hexp
      rw [Real.rpow_add (by linarith), Real.rpow_one] at hrpow_ge
      have hmul1 : (4 * Bmax / rhoCubic) * |yLine c ⟨3, by omega⟩| ≤
          |yLine c ⟨3, by omega⟩| * |yLine c ⟨3, by omega⟩| ^ ((1 : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hbig4 (abs_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_left (hmul1.trans hrpow_ge) rhoCubic_pos.le
      have hsimp : rhoCubic * ((4 * Bmax / rhoCubic) * |yLine c ⟨3, by omega⟩|) =
          4 * Bmax * |yLine c ⟨3, by omega⟩| := by
        field_simp [rhoCubic_pos.ne']
      rw [hsimp] at hmul2
      exact hyi.trans hmul2
  obtain ⟨hzt_an, _, hcomp⟩ := hzTail (yLine c) hy3_ne heq7
  refine ⟨hzt_an.comp (hyLine_an c), ?_⟩
  have hxt : (X + C t).comp (X + C (-t)) = X := by
    simp only [add_comp, X_comp, C_comp, add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
  have hrecon : P + C c * X ^ 3 = C a * (centeredMonicPoly r (yLine c)).comp (X + C (-t)) := by
    rw [hyLine_poly, add_comp]
    dsimp only [Q]
    rw [mul_comp, C_comp, Polynomial.comp_assoc, hxt, Polynomial.comp_X, mul_comp, C_comp, pow_comp, hxt]
    have hmul1 : C a * (C a⁻¹ * P + C (c / a) * X ^ 3) =
        (C a * C a⁻¹) * P + (C a * C (c / a)) * X ^ 3 := by ring
    rw [hmul1, ← map_mul, ← map_mul, mul_inv_cancel₀ hlead, mul_div_cancel₀ _ hlead, map_one, one_mul]
  rw [hrecon]
  have h1 : X + C (-t) = C 1 * X + C (-t) := by simp
  rw [h1]
  exact computes_affine_comp hcomp

/-! ### 4. Open Neighborhood `interior (TypicalCost.E m r)` & Compact Reduction Eq. (8) -/

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hat
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any certified chart around `X^r + X^3` yields a nonempty interior in `TypicalCost.E m r`. -/
theorem interior_E_nonempty_of_chart {m r : ℕ} (hr : 4 < r)
    (poly : VecN (r - 1) → ℝ[X]) (map : VecN (r - 1) → VecN (r - 1))
    (hmap_def : ∀ z i, map z i = (poly z).coeff i.val - (if i.val = 3 then 1 else 0))
    (hcentered : ∀ z, (poly z).natDegree ≤ r ∧ (poly z).coeff r = 1 ∧ (poly z).coeff (r - 1) = 0)
    (ψ : VecN (r - 1) → VecN (r - 1))
    (hψ : ∀ y : VecN (r - 1), (∀ i, |y i| ≤ rhoCubic) →
      map (ψ y) = y ∧ Computes (inputs ℝ) m (poly (ψ y))) :
    (interior (TypicalCost.E m r)).Nonempty := by
  let v0 : Fin (r + 1) → ℝ := fun i => if i.val = r then 1 else if i.val = 3 then 1 else 0
  have hv0 : v0 (Fin.last r) ≠ 0 := by simp [v0]
  let x0 : TypicalCost.Targets r := ⟨v0, hv0⟩
  let cMap : TypicalCost.Targets r → VecN (r - 1) := fun x i =>
    let a := x.val (Fin.last r)
    let t := -x.val ⟨r - 1, by omega⟩ / ((r : ℝ) * a)
    let P : ℝ[X] := ∑ j : Fin (r + 1), C (x.val j) * X ^ j.val
    (C a⁻¹ * P.comp (X + C t)).coeff i.val - (if i.val = 3 then 1 else 0)
  have hcMap_cont : Continuous cMap := by
    rw [continuous_pi_iff]
    intro i
    have ha_cont : Continuous (fun x : TypicalCost.Targets r => x.val (Fin.last r)) :=
      (continuous_apply (Fin.last r)).comp continuous_subtypeVal
    have ha_ne : ∀ x : TypicalCost.Targets r, x.val (Fin.last r) ≠ 0 := fun x => x.property
    have hpred_cont : Continuous (fun x : TypicalCost.Targets r => x.val ⟨r - 1, by omega⟩) :=
      (continuous_apply (⟨r - 1, by omega⟩ : Fin (r + 1))).comp continuous_subtypeVal
    have ht_cont : Continuous (fun x : TypicalCost.Targets r =>
        -x.val ⟨r - 1, by omega⟩ / ((r : ℝ) * x.val (Fin.last r))) :=
      Continuous.div hpred_cont.neg (continuous_const.mul ha_cont)
        (fun x => mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (ha_ne x))
    have hcoeff_eq : ∀ x : TypicalCost.Targets r,
        cMap x i = (x.val (Fin.last r))⁻¹ *
          (∑ j : Fin (r + 1), x.val j *
            (∑ k ∈ Finset.range (j.val + 1),
              if i.val = k then (-x.val ⟨r - 1, by omega⟩ / ((r : ℝ) * x.val (Fin.last r))) ^ (j.val - k) *
                (j.val.choose k : ℝ) else 0)) - (if i.val = 3 then 1 else 0) := by
      intro x
      dsimp only [cMap]
      rw [coeff_C_mul, Polynomial.sum_comp, coeff_finset_sum_eq]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, add_pow, coeff_finset_sum_eq]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow]
      by_cases hik : i.val = k <;> simp [hik]
    simp_rw [hcoeff_eq]
    refine Continuous.sub (Continuous.mul (ha_cont.inv₀ ha_ne) ?_) continuous_const
    refine cont_finset_sum Finset.univ _ fun j _ => Continuous.mul
      ((continuous_apply j).comp continuous_subtypeVal) ?_
    refine cont_finset_sum (Finset.range (j.val + 1)) _ fun k _ => ?_
    by_cases hik : i.val = k
    · simp only [hik, ite_true]; exact (ht_cont.pow _).mul continuous_const
    · simp only [hik, ite_false]; exact continuous_const
  have hcMap_x0 : ∀ i : Fin (r - 1), cMap x0 i = 0 := by
    intro i
    dsimp only [cMap, x0, v0]
    have hlast : (Fin.last r).val = r := rfl
    simp only [hlast, ite_true, show r - 1 ≠ r by omega, show r - 1 ≠ 3 by omega,
      ite_false, neg_zero, zero_div, map_zero, add_zero, Polynomial.comp_X, inv_one, map_one, one_mul]
    rw [coeff_finset_sum_eq]
    rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one, show i.val ≠ r by omega, ite_false]
      by_cases hi3 : i.val = 3 <;> simp [hi3]
    · intro j _ hji
      have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      simp [coeff_C_mul, coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let U : Set (TypicalCost.Targets r) := {x | ∀ i : Fin (r - 1), |cMap x i| < rhoCubic}
  have hU_open : IsOpen U := by
    have : U = ⋂ i : Fin (r - 1), {x | |cMap x i| < rhoCubic} := by ext x; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp ((continuous_apply i).comp hcMap_cont)) continuous_const
  have hx0_U : x0 ∈ U := fun i => by rw [hcMap_x0 i, abs_zero]; exact rhoCubic_pos
  have hU_sub : U ⊆ TypicalCost.E m r := by
    intro x hx
    obtain ⟨hmap, hcomp⟩ := hψ (cMap x) (fun i => (hx i).le)
    let a := x.val (Fin.last r)
    let t := -x.val ⟨r - 1, by omega⟩ / ((r : ℝ) * a)
    let P : ℝ[X] := ∑ j : Fin (r + 1), C (x.val j) * X ^ j.val
    have hP_coeff : ∀ j : Fin (r + 1), P.coeff j.val = x.val j := fun j => by
      dsimp only [P]
      rw [coeff_finset_sum_eq, Finset.sum_eq_single j]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro k _ hk; simp [coeff_C_mul, coeff_X_pow, show j.val ≠ k.val by intro h; exact hk (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_deg : P.natDegree = r := by
      apply le_antisymm
      · refine (natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le r, fun j _ => (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))⟩
      · exact le_natDegree_of_ne_zero (by rw [show r = (Fin.last r).val from rfl, hP_coeff (Fin.last r)]; exact x.property)
    have hpoly_eq : poly (ψ (cMap x)) = C a⁻¹ * P.comp (X + C t) := by
      have ha_ne : a ≠ 0 := x.property
      have hQ_deg : (C a⁻¹ * P.comp (X + C t)).natDegree ≤ r :=
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_comp, natDegree_X_add_C, mul_one, hP_deg])
      have hQ_top : (C a⁻¹ * P.comp (X + C t)).coeff r = 1 := by
        rw [coeff_C_mul]
        have h1 : (P.comp (X + C t)).natDegree = r := by
          rw [natDegree_comp, natDegree_X_add_C, mul_one, hP_deg]
        have h2 : (P.comp (X + C t)).leadingCoeff = P.leadingCoeff := by
          rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
            leadingCoeff_X_add_C, one_pow, mul_one]
        have h3 : (P.comp (X + C t)).coeff r = a := by
          calc (P.comp (X + C t)).coeff r
              = (P.comp (X + C t)).coeff (P.comp (X + C t)).natDegree := by rw [h1]
            _ = (P.comp (X + C t)).leadingCoeff := rfl
            _ = P.leadingCoeff := h2
            _ = P.coeff P.natDegree := rfl
            _ = P.coeff (Fin.last r).val := by rw [hP_deg]; rfl
            _ = a := hP_coeff (Fin.last r)
        rw [h3, inv_mul_cancel₀ ha_ne]
      have hQ_pred : (C a⁻¹ * P.comp (X + C t)).coeff (r - 1) = 0 := by
        rw [coeff_C_mul, comp_X_add_C_coeff_pred (by omega) P hP_deg t]
        have hPr : P.coeff r = x.val (Fin.last r) := hP_coeff (Fin.last r)
        have hPp : P.coeff (r - 1) = x.val ⟨r - 1, by omega⟩ := hP_coeff ⟨r - 1, by omega⟩
        rw [hPr, hPp]
        dsimp only [t, a]
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [ha_ne, hr0]; rw [div_self ha_ne]; ring
      ext k
      by_cases hk : k < r - 1
      · have hmk := congrFun hmap ⟨k, hk⟩
        rw [hmap_def] at hmk
        dsimp only [cMap] at hmk
        linarith
      · by_cases hk1 : k = r - 1
        · subst hk1; rw [(hcentered _).2.2, hQ_pred]
        · by_cases hk2 : k = r
          · subst hk2; rw [(hcentered _).2.1, hQ_top]
          · have hgt : r < k := by omega
            rw [coeff_eq_zero_of_natDegree_lt ((hcentered _).1.trans_lt hgt),
              coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt)]
    have hxt : (X + C t).comp (X + C (-t)) = X := by
      simp only [add_comp, X_comp, C_comp, add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
    have hP_eq : P = C a * (poly (ψ (cMap x))).comp (X + C (-t)) := by
      rw [hpoly_eq, mul_comp, C_comp, Polynomial.comp_assoc, hxt, Polynomial.comp_X,
        ← mul_assoc, ← map_mul, mul_inv_cancel₀ x.property, map_one, one_mul]
    have hP_comp : Computes (inputs ℝ) m P := by
      rw [hP_eq]
      have h1 : X + C (-t) = C 1 * X + C (-t) := by simp
      rw [h1]
      exact computes_affine_comp hcomp
    exact ⟨P, m, le_rfl, hP_comp, hP_deg, fun j => (hP_coeff j).symm⟩
  exact ⟨x0, interior_maximal hU_sub hU_open hx0_U⟩

/-- Index set `{i : Fin (r - 1) | i.val ≠ 3}` for `H(a)` in Eq. (8). -/
def nonCubicIdx (r : ℕ) : Finset (Fin (r - 1)) :=
  Finset.univ.filter (fun i : Fin (r - 1) => i.val ≠ 3)

lemma nonCubicIdx_nonempty {r : ℕ} (hr : 4 < r) : (nonCubicIdx r).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (⟨0, by omega⟩ : Fin (r - 1)).val ≠ 3 by simp⟩⟩

/-- Weighted homogeneous norm `H(a) = max_{i ≠ 3} |y_i|^(1/(r-i))` from Eq. (8). -/
def cubicHNorm (r : ℕ) (hr : 4 < r) (y : VecN (r - 1)) : ℝ :=
  (nonCubicIdx r).sup' (nonCubicIdx_nonempty hr)
    (fun i => |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)))

/-- Compact reduction set from Eq. (8): `{y | H(a) = 1 ∧ |y_3| ≤ 2^(31*(r-3)/2)}`. -/
def cubicCompactSet (r : ℕ) (hr : 4 < r) : Set (VecN (r - 1)) :=
  {y | cubicHNorm r hr y = 1 ∧ |y ⟨3, by omega⟩| ≤ (2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2)}

/-- Centered monic slice of `m`-multiplication outputs of degree `r`. -/
def centeredMonicOutputs (m r : ℕ) : Set (VecN (r - 1)) :=
  {y | Computes (inputs ℝ) m (centeredMonicPoly r y)}

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hcont : Continuous (fun x => max (f a x) (t.sup' ht (fun i => f i x))) :=
        (hf a (Finset.mem_insert_self a t)).max (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
          (fun x => max (f a x) (t.sup' ht (fun i => f i x))) := by
        funext x; rw [Finset.sup'_insert]
      rw [heq]; exact hcont
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

lemma continuous_cubicHNorm (r : ℕ) (hr : 4 < r) : Continuous (cubicHNorm r hr) := by
  unfold cubicHNorm
  refine continuous_finset_sup' (nonCubicIdx r) (nonCubicIdx_nonempty hr) _ fun i _ => ?_
  exact Continuous.rpow (continuous_abs.comp (continuous_apply i)) continuous_const fun _ => Or.inr (div_pos one_pos (Nat.cast_pos.mpr (by omega)))

lemma cubicHNorm_nonneg (r : ℕ) (hr : 4 < r) (y : VecN (r - 1)) : 0 ≤ cubicHNorm r hr y := by
  unfold cubicHNorm
  refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin (r - 1) => |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin (r - 1)), show (⟨0, by omega⟩ : Fin (r - 1)).val ≠ 3 by simp⟩))
  exact Real.rpow_nonneg (abs_nonneg _) _

lemma isCompact_cubicCompactSet (r : ℕ) (hr : 4 < r) : IsCompact (cubicCompactSet r hr) := by
  have hclosed : IsClosed (cubicCompactSet r hr) := by
    have heq : cubicCompactSet r hr =
        {y | cubicHNorm r hr y = 1} ∩
        {y | |y ⟨3, by omega⟩| ≤ (2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2)} := rfl
    rw [heq]
    exact (isClosed_eq (continuous_cubicHNorm r hr) continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_apply (⟨3, by omega⟩ : Fin (r - 1)))) continuous_const)
  let B : ℝ := max 1 ((2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2))
  have hsub : cubicCompactSet r hr ⊆ Metric.closedBall (0 : VecN (r - 1)) B := by
    intro y ⟨hH, hy3⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    by_cases hi3 : i.val = 3
    · have hi_eq : i = ⟨3, by omega⟩ := Fin.ext hi3
      rw [hi_eq]; exact hy3.trans (le_max_right _ _)
    · have hmem : i ∈ nonCubicIdx r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
      have hle1 : |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) ≤ 1 :=
        calc |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ))
            ≤ cubicHNorm r hr y :=
              Finset.le_sup' (f := fun j : Fin (r - 1) => |y j| ^ ((1 : ℝ) / ((r - j.val : ℕ) : ℝ))) hmem
          _ = 1 := hH
      have hri_pos : (0 : ℝ) < ((r - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hyi1 : |y i| ≤ 1 := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle1 hri_pos.le
        rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hri_pos.ne', Real.rpow_one, Real.one_rpow] at hpow
        exact hpow
      exact hyi1.trans (le_max_left _ _)
  exact (isCompact_closedBall (0 : VecN (r - 1)) B).of_isClosed_subset hclosed hsub

/-- Compact-set reduction Eq. (8): full density of `centeredMonicOutputs m r` holds iff
the compact set `cubicCompactSet r hr` lies in `closure (centeredMonicOutputs m r)`. -/
theorem compact_reduction_of_chart {m r : ℕ} (hr : 4 < r) (hodd : Odd (r - 3))
    (poly : VecN (r - 1) → ℝ[X]) (map : VecN (r - 1) → VecN (r - 1))
    (hmap_def : ∀ z i, map z i = (poly z).coeff i.val - (if i.val = 3 then 1 else 0))
    (hcentered : ∀ z, (poly z).natDegree ≤ r ∧ (poly z).coeff r = 1 ∧ (poly z).coeff (r - 1) = 0)
    (ψ : VecN (r - 1) → VecN (r - 1))
    (hψ : ∀ y : VecN (r - 1), (∀ i, |y i| ≤ rhoCubic) →
      map (ψ y) = y ∧ AnalyticAt ℝ ψ y ∧ Computes (inputs ℝ) m (poly (ψ y))) :
    Dense (centeredMonicOutputs m r) ↔ cubicCompactSet r hr ⊆ closure (centeredMonicOutputs m r) := by
  constructor
  · intro hd y _; exact hd y
  · intro hcomp_sub y
    obtain ⟨zTail, hzTail⟩ := centered_monic_tail_of_chart hr hodd poly map hmap_def hcentered ψ hψ
    have hH_nn := cubicHNorm_nonneg r hr y
    rcases eq_or_lt_of_le hH_nn with hH0 | hHpos
    · have hy0 : ∀ i : Fin (r - 1), i.val ≠ 3 → y i = 0 := by
        intro i hi3
        have hmem : i ∈ nonCubicIdx r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
        have hle : |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) ≤ 0 := by
          have h1 : |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) ≤ cubicHNorm r hr y :=
            Finset.le_sup' (f := fun j : Fin (r - 1) => |y j| ^ ((1 : ℝ) / ((r - j.val : ℕ) : ℝ))) hmem
          linarith
        have h0 : |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) = 0 :=
          le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) _)
        have hri_pos : (0 : ℝ) < ((r - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have habs : |y i| = 0 := by
          have := congrArg (fun u : ℝ => u ^ ((r - i.val : ℕ) : ℝ)) h0
          rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hri_pos.ne', Real.rpow_one,
            Real.zero_rpow hri_pos.ne'] at this
          exact this
        exact abs_eq_zero.mp habs
      rw [Metric.mem_closure_iff]
      intro ε hε
      let y' : VecN (r - 1) := fun i => if i.val = 3 then y i + (if y ⟨3, by omega⟩ = 0 then ε / 2 else 0) else 0
      have hy'3 : y' ⟨3, by omega⟩ ≠ 0 := by
        dsimp only [y']; simp only [ite_true]
        by_cases h0 : y ⟨3, by omega⟩ = 0
        · simp only [h0, ite_true, zero_add]; linarith
        · simp only [h0, ite_false, add_zero]; exact h0
      have hy'_mem : y' ∈ centeredMonicOutputs m r := by
        have heq7 : ∀ i : Fin (r - 1), i.val ≠ 3 →
            |y' i| ≤ rhoCubic * |y' ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
          intro i hi3
          dsimp only [y']; simp only [hi3, ite_false, abs_zero]
          exact mul_nonneg rhoCubic_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
        exact (hzTail y' hy'3 heq7).2.2
      refine ⟨y', hy'_mem, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      by_cases hi3 : i.val = 3
      · have hi_eq : i = ⟨3, by omega⟩ := Fin.ext hi3
        rw [hi_eq]
        dsimp only [y']; simp only [ite_true]
        by_cases h0 : y ⟨3, by omega⟩ = 0
        · simp only [h0, ite_true, zero_add, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < ε / 2)]; linarith
        · simp only [h0, ite_false, add_zero, sub_self, abs_zero]; exact hε
      · dsimp only [y']; simp only [hi3, ite_false, hy0 i hi3, sub_self, abs_zero]; exact hε
    · set h := cubicHNorm r hr y
      let dil : ℝ → VecN (r - 1) → VecN (r - 1) := fun t v i => v i / t ^ (r - i.val)
      let y' : VecN (r - 1) := dil h y
      have hH_y' : cubicHNorm r hr y' = 1 := by
        unfold cubicHNorm
        have hterm : ∀ i : Fin (r - 1),
            |y' i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) =
            |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) / h := by
          intro i
          dsimp only [y', dil]
          have hri_pos : (0 : ℝ) < ((r - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_div, abs_pow, abs_of_pos hHpos, Real.div_rpow (abs_nonneg _) (pow_nonneg hHpos.le _),
            ← Real.rpow_natCast, ← Real.rpow_mul hHpos.le, mul_one_div_cancel hri_pos.ne', Real.rpow_one]
        simp_rw [hterm]
        have hsup_div : (nonCubicIdx r).sup' (nonCubicIdx_nonempty hr)
            (fun i => |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) / h) =
            ((nonCubicIdx r).sup' (nonCubicIdx_nonempty hr)
              (fun i => |y i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)))) / h := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]
            intro i hi
            exact div_le_div_of_nonneg_right (Finset.le_sup' (f := fun j : Fin (r - 1) => |y j| ^ ((1 : ℝ) / ((r - j.val : ℕ) : ℝ))) hi) hHpos.le
          · rw [div_le_iff₀ hHpos, Finset.sup'_le_iff]
            intro i hi
            rw [← div_le_iff₀ hHpos]
            exact Finset.le_sup' (f := fun j : Fin (r - 1) => |y j| ^ ((1 : ℝ) / ((r - j.val : ℕ) : ℝ)) / h) hi
        rw [hsup_div]
        exact div_self hHpos.ne'
      have hy'_cl : y' ∈ closure (centeredMonicOutputs m r) := by
        by_cases hle : |y' ⟨3, by omega⟩| ≤ (2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2)
        · exact hcomp_sub ⟨hH_y', hle⟩
        · apply subset_closure
          have hgt : (2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2) < |y' ⟨3, by omega⟩| := not_le.mp hle
          have hy'3 : y' ⟨3, by omega⟩ ≠ 0 := abs_pos.mp ((Real.rpow_pos_of_pos (by norm_num) _).trans hgt)
          have heq7 : ∀ i : Fin (r - 1), i.val ≠ 3 →
              |y' i| ≤ rhoCubic * |y' ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
            intro i hi3
            have hmem : i ∈ nonCubicIdx r := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi3⟩
            have hle1 : |y' i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ)) ≤ 1 :=
              calc |y' i| ^ ((1 : ℝ) / ((r - i.val : ℕ) : ℝ))
                  ≤ cubicHNorm r hr y' :=
                    Finset.le_sup' (f := fun j : Fin (r - 1) => |y' j| ^ ((1 : ℝ) / ((r - j.val : ℕ) : ℝ))) hmem
                _ = 1 := hH_y'
            have hri_pos : (0 : ℝ) < ((r - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hyi1 : |y' i| ≤ 1 := by
              have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle1 hri_pos.le
              rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hri_pos.ne', Real.rpow_one, Real.one_rpow] at hpow
              exact hpow
            have hy3_ge1 : 1 ≤ |y' ⟨3, by omega⟩| := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2) :=
                Real.one_le_rpow (by norm_num) (by positivity)
              linarith
            have hexp : (2 : ℝ) / ((r - 3 : ℕ) : ℝ) ≤ ((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
              have : 2 ≤ r - i.val := by omega
              exact_mod_cast this
            have hrpow1 := Real.rpow_le_rpow_of_exponent_le hy3_ge1 hexp
            have hrpow2 : (2 : ℝ) ^ (31 : ℝ) ≤ |y' ⟨3, by omega⟩| ^ ((2 : ℝ) / ((r - 3 : ℕ) : ℝ)) := by
              have hr3_ne : ((r - 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hcalc : ((2 : ℝ) ^ (((31 * (r - 3) : ℕ) : ℝ) / 2)) ^ ((2 : ℝ) / ((r - 3 : ℕ) : ℝ)) =
                  (2 : ℝ) ^ (31 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]
                congr 1
                push_cast
                field_simp [hr3_ne]
              rw [← hcalc]
              exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hgt.le (by positivity)
            have hrho_mul : rhoCubic * (2 : ℝ) ^ (31 : ℝ) = 1 := by
              unfold rhoCubic
              rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
              norm_num
            calc |y' i| ≤ 1 := hyi1
              _ = rhoCubic * (2 : ℝ) ^ (31 : ℝ) := hrho_mul.symm
              _ ≤ rhoCubic * |y' ⟨3, by omega⟩| ^ ((2 : ℝ) / ((r - 3 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow2 rhoCubic_pos.le
              _ ≤ rhoCubic * |y' ⟨3, by omega⟩| ^ (((r - i.val : ℕ) : ℝ) / ((r - 3 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hrpow1 rhoCubic_pos.le
          exact (hzTail y' hy'3 heq7).2.2
      let undil : VecN (r - 1) → VecN (r - 1) := fun v i => v i * h ^ (r - i.val)
      have hundil_cont : Continuous undil := by
        rw [continuous_pi_iff]
        intro i
        exact (continuous_apply i).mul continuous_const
      have hundil_y' : undil y' = y := by
        ext i; dsimp only [undil, y', dil]
        exact div_mul_cancel₀ _ (pow_ne_zero _ hHpos.ne')
      have hundil_maps : MapsTo undil (centeredMonicOutputs m r) (centeredMonicOutputs m r) := by
        intro v hv
        change Computes (inputs ℝ) m (centeredMonicPoly r (undil v))
        have heq : centeredMonicPoly r (undil v) = C (h ^ r) * (centeredMonicPoly r v).comp (C h⁻¹ * X) := by
          ext k
          rw [coeff_C_mul, comp_C_mul_X_coeff]
          by_cases hk : k < r - 1
          · rw [centeredMonicPoly_coeff_lt _ hk, centeredMonicPoly_coeff_lt _ hk]
            dsimp only [undil]
            have hpow : h ^ r = h ^ (r - k) * h ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, inv_pow]
            have hhk : h ^ k ≠ 0 := pow_ne_zero k hHpos.ne'
            field_simp [hhk]
          · by_cases hk1 : k = r - 1
            · subst hk1; rw [centeredMonicPoly_coeff_pred (by omega), centeredMonicPoly_coeff_pred (by omega)]; ring
            · by_cases hk2 : k = r
              · subst k; rw [centeredMonicPoly_coeff_top, centeredMonicPoly_coeff_top, one_mul, inv_pow]
                exact (mul_inv_cancel₀ (pow_ne_zero r hHpos.ne')).symm
              · have hgt : r < k := by omega
                rw [coeff_eq_zero_of_natDegree_lt ((centeredMonicPoly_natDegree _).symm ▸ hgt),
                  coeff_eq_zero_of_natDegree_lt ((centeredMonicPoly_natDegree _).symm ▸ hgt)]; ring
        rw [heq]
        have h0 : C h⁻¹ * X = C h⁻¹ * X + C 0 := by simp
        rw [h0]
        exact computes_affine_comp hv
      rw [← hundil_y']
      exact hundil_maps.closure hundil_cont hy'_cl

/-! ### 5. Instantiations for `(m, r) ∈ {(6, 32), (7, 44), (8, 56)}` -/

private lemma cubic6Map_eq (z : VecN 31) (i : Fin 31) :
    cubic6Map z i = (cubic6Poly z).coeff i.val - (if i.val = 3 then 1 else 0) := by
  simp [cubic6Map, coeff_X_pow]

private lemma cubic7Map_eq (z : VecN 43) (i : Fin 43) :
    cubic7Map z i = (cubic7Poly z).coeff i.val - (if i.val = 3 then 1 else 0) := by
  simp [cubic7Map, coeff_X_pow]

private lemma cubic8Map_eq (z : VecN 55) (i : Fin 55) :
    cubic8Map z i = (cubic8Poly z).coeff i.val - (if i.val = 3 then 1 else 0) := by
  simp [cubic8Map, coeff_X_pow]

theorem cubic6_eq7_tail :
    ∃ zTail : VecN 31 → VecN 31,
      ∀ y : VecN 31, y ⟨3, by omega⟩ ≠ 0 →
        (∀ i : Fin 31, i.val ≠ 3 →
          |y i| ≤ rhoCubic * |y ⟨3, by omega⟩| ^ (((32 - i.val : ℕ) : ℝ) / ((29 : ℕ) : ℝ))) →
        AnalyticAt ℝ zTail y ∧
        C ((signedOddRoot 29 (y ⟨3, by omega⟩)) ^ 32) *
          (cubic6Poly (zTail y)).comp (C ((signedOddRoot 29 (y ⟨3, by omega⟩))⁻¹) * X) =
          centeredMonicPoly 32 y ∧
        Computes (inputs ℝ) 6 (centeredMonicPoly 32 y) := by
  obtain ⟨ψ, hψ⟩ := cubic6_analytic_inverse
  exact centered_monic_tail_of_chart (m := 6) (r := 32) (by omega) ⟨14, by omega⟩
    cubic6Poly cubic6Map cubic6Map_eq cubic6Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩)

theorem cubic7_eq7_tail :
    ∃ zTail : VecN 43 → VecN 43,
      ∀ y : VecN 43, y ⟨3, by omega⟩ ≠ 0 →
        (∀ i : Fin 43, i.val ≠ 3 →
          |y i| ≤ rhoCubic * |y ⟨3, by omega⟩| ^ (((44 - i.val : ℕ) : ℝ) / ((41 : ℕ) : ℝ))) →
        AnalyticAt ℝ zTail y ∧
        C ((signedOddRoot 41 (y ⟨3, by omega⟩)) ^ 44) *
          (cubic7Poly (zTail y)).comp (C ((signedOddRoot 41 (y ⟨3, by omega⟩))⁻¹) * X) =
          centeredMonicPoly 44 y ∧
        Computes (inputs ℝ) 7 (centeredMonicPoly 44 y) := by
  obtain ⟨ψ, hψ⟩ := cubic7_analytic_inverse
  exact centered_monic_tail_of_chart (m := 7) (r := 44) (by omega) ⟨20, by omega⟩
    cubic7Poly cubic7Map cubic7Map_eq cubic7Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩)

theorem cubic8_eq7_tail :
    ∃ zTail : VecN 55 → VecN 55,
      ∀ y : VecN 55, y ⟨3, by omega⟩ ≠ 0 →
        (∀ i : Fin 55, i.val ≠ 3 →
          |y i| ≤ rhoCubic * |y ⟨3, by omega⟩| ^ (((56 - i.val : ℕ) : ℝ) / ((53 : ℕ) : ℝ))) →
        AnalyticAt ℝ zTail y ∧
        C ((signedOddRoot 53 (y ⟨3, by omega⟩)) ^ 56) *
          (cubic8Poly (zTail y)).comp (C ((signedOddRoot 53 (y ⟨3, by omega⟩))⁻¹) * X) =
          centeredMonicPoly 56 y ∧
        Computes (inputs ℝ) 8 (centeredMonicPoly 56 y) := by
  obtain ⟨ψ, hψ⟩ := cubic8_analytic_inverse
  exact centered_monic_tail_of_chart (m := 8) (r := 56) (by omega) ⟨26, by omega⟩
    cubic8Poly cubic8Map cubic8Map_eq cubic8Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩)

/-- Theorem 1 (`CUBIC-LINE.md`) at `m = 6, r = 32` (no genericity assumptions). -/
theorem cubic6_theorem1_tails (P : ℝ[X]) (hdeg : P.natDegree = 32) :
    ∃ M : ℝ, 0 < M ∧ ∃ zLine : ℝ → VecN 31,
      ∀ c : ℝ, M ≤ |c| → AnalyticAt ℝ zLine c ∧ Computes (inputs ℝ) 6 (P + C c * X ^ 3) := by
  obtain ⟨ψ, hψ⟩ := cubic6_analytic_inverse
  exact general_cubic_line_of_chart (m := 6) (r := 32) (by omega) ⟨14, by omega⟩
    cubic6Poly cubic6Map cubic6Map_eq cubic6Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩) P hdeg

/-- Theorem 1 (`CUBIC-LINE.md`) at `m = 7, r = 44` (no genericity assumptions). -/
theorem cubic7_theorem1_tails (P : ℝ[X]) (hdeg : P.natDegree = 44) :
    ∃ M : ℝ, 0 < M ∧ ∃ zLine : ℝ → VecN 43,
      ∀ c : ℝ, M ≤ |c| → AnalyticAt ℝ zLine c ∧ Computes (inputs ℝ) 7 (P + C c * X ^ 3) := by
  obtain ⟨ψ, hψ⟩ := cubic7_analytic_inverse
  exact general_cubic_line_of_chart (m := 7) (r := 44) (by omega) ⟨20, by omega⟩
    cubic7Poly cubic7Map cubic7Map_eq cubic7Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩) P hdeg

/-- Theorem 1 (`CUBIC-LINE.md`) at `m = 8, r = 56` (no genericity assumptions). -/
theorem cubic8_theorem1_tails (P : ℝ[X]) (hdeg : P.natDegree = 56) :
    ∃ M : ℝ, 0 < M ∧ ∃ zLine : ℝ → VecN 55,
      ∀ c : ℝ, M ≤ |c| → AnalyticAt ℝ zLine c ∧ Computes (inputs ℝ) 8 (P + C c * X ^ 3) := by
  obtain ⟨ψ, hψ⟩ := cubic8_analytic_inverse
  exact general_cubic_line_of_chart (m := 8) (r := 56) (by omega) ⟨26, by omega⟩
    cubic8Poly cubic8Map cubic8Map_eq cubic8Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩) P hdeg

/-- `HasOpen 6 32`: `interior (TypicalCost.E 6 32)` is nonempty. -/
theorem interior_E_6_32_nonempty : (interior (TypicalCost.E 6 32)).Nonempty := by
  obtain ⟨ψ, hψ⟩ := cubic6_analytic_inverse
  exact interior_E_nonempty_of_chart (m := 6) (r := 32) (by omega)
    cubic6Poly cubic6Map cubic6Map_eq cubic6Poly_centered ψ
    (fun y hy => let ⟨_, hm, _, _, hc⟩ := hψ y hy; ⟨hm, hc⟩)

/-- `HasOpen 7 44`: `interior (TypicalCost.E 7 44)` is nonempty. -/
theorem interior_E_7_44_nonempty : (interior (TypicalCost.E 7 44)).Nonempty := by
  obtain ⟨ψ, hψ⟩ := cubic7_analytic_inverse
  exact interior_E_nonempty_of_chart (m := 7) (r := 44) (by omega)
    cubic7Poly cubic7Map cubic7Map_eq cubic7Poly_centered ψ
    (fun y hy => let ⟨_, hm, _, _, _, hc⟩ := hψ y hy; ⟨hm, hc⟩)

/-- `HasOpen 8 56`: `interior (TypicalCost.E 8 56)` is nonempty. -/
theorem interior_E_8_56_nonempty : (interior (TypicalCost.E 8 56)).Nonempty := by
  obtain ⟨ψ, hψ⟩ := cubic8_analytic_inverse
  exact interior_E_nonempty_of_chart (m := 8) (r := 56) (by omega)
    cubic8Poly cubic8Map cubic8Map_eq cubic8Poly_centered ψ
    (fun y hy => let ⟨_, hm, _, _, _, hc⟩ := hψ y hy; ⟨hm, hc⟩)

/-- Compact-set reduction Eq. (8) for `(6, 32)`. -/
theorem cubic6_compact_reduction :
    Dense (centeredMonicOutputs 6 32) ↔
      cubicCompactSet 32 (by omega) ⊆ closure (centeredMonicOutputs 6 32) := by
  obtain ⟨ψ, hψ⟩ := cubic6_analytic_inverse
  exact compact_reduction_of_chart (m := 6) (r := 32) (by omega) ⟨14, by omega⟩
    cubic6Poly cubic6Map cubic6Map_eq cubic6Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩)

/-- Compact-set reduction Eq. (8) for `(7, 44)`. -/
theorem cubic7_compact_reduction :
    Dense (centeredMonicOutputs 7 44) ↔
      cubicCompactSet 44 (by omega) ⊆ closure (centeredMonicOutputs 7 44) := by
  obtain ⟨ψ, hψ⟩ := cubic7_analytic_inverse
  exact compact_reduction_of_chart (m := 7) (r := 44) (by omega) ⟨20, by omega⟩
    cubic7Poly cubic7Map cubic7Map_eq cubic7Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩)

/-- Compact-set reduction Eq. (8) for `(8, 56)`. -/
theorem cubic8_compact_reduction :
    Dense (centeredMonicOutputs 8 56) ↔
      cubicCompactSet 56 (by omega) ⊆ closure (centeredMonicOutputs 8 56) := by
  obtain ⟨ψ, hψ⟩ := cubic8_analytic_inverse
  exact compact_reduction_of_chart (m := 8) (r := 56) (by omega) ⟨26, by omega⟩
    cubic8Poly cubic8Map cubic8Map_eq cubic8Poly_centered ψ
    (fun y hy => let ⟨_, hm, ha, _, _, hc⟩ := hψ y hy; ⟨hm, ha, hc⟩)

/-! ### 6. Algebraic Projections `8 → 7` (Eq. (5)) and `7 → 6` (Eq. (6)) with Explicit Sections -/

/-- Explicit projection `proj8to7 : VecN 55 → VecN 43` from `CUBIC-LINE.md` §2 Eq. (5). -/
def proj8to7 (z : VecN 55) : VecN 43 := fun i =>
  let b := z 29
  let g := z 41
  let f := z 40 - b * g
  let d := z 50
  match i.val with
  | 0 => z 0 | 1 => z 1 | 2 => z 2 | 3 => z 3 | 4 => z 4 | 5 => z 5 | 6 => z 6 | 7 => z 7
  | 8 => z 8 | 9 => z 9 | 10 => z 10 | 11 => z 11 | 12 => z 12 | 13 => z 13 | 14 => z 14
  | 15 => z 15 | 16 => z 16 | 17 => z 17 | 18 => z 18 | 19 => z 19 | 20 => z 20 | 21 => z 21
  | 22 => z 22 | 23 => z 23
  | 24 => b
  | 25 => z 28 | 26 => z 27 | 27 => z 26 | 28 => z 25 | 29 => z 24 | 30 => f
  | 31 => z 34 | 32 => z 33 | 33 => z 32 | 34 => z 31 | 35 => z 30 | 36 => g
  | 37 => z 39 - f * z 34 - g * z 28
  | 38 => z 38 - f * z 33 - g * z 27
  | 39 => z 37 - f * z 32 - g * z 26
  | 40 => z 36 - f * z 31 - g * z 25
  | 41 => z 35 - f * z 30 - g * z 24
  | _ => d - f * g

/-- Zero-extension section `sec7to8 : VecN 43 → VecN 55` of `proj8to7` (`J = 0`, `D = d T`). -/
def sec7to8 (w : VecN 43) : VecN 55 := fun i =>
  let b := w 24
  let f := w 30
  let g := w 36
  let d := w 42 + f * g
  match i.val with
  | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => w 4 | 5 => w 5 | 6 => w 6 | 7 => w 7
  | 8 => w 8 | 9 => w 9 | 10 => w 10 | 11 => w 11 | 12 => w 12 | 13 => w 13 | 14 => w 14
  | 15 => w 15 | 16 => w 16 | 17 => w 17 | 18 => w 18 | 19 => w 19 | 20 => w 20 | 21 => w 21
  | 22 => w 22 | 23 => w 23
  | 24 => w 29 | 25 => w 28 | 26 => w 27 | 27 => w 26 | 28 => w 25 | 29 => b
  | 30 => w 35 | 31 => w 34 | 32 => w 33 | 33 => w 32 | 34 => w 31
  | 35 => w 41 + f * w 35 + g * w 29
  | 36 => w 40 + f * w 34 + g * w 28
  | 37 => w 39 + f * w 33 + g * w 27
  | 38 => w 38 + f * w 32 + g * w 26
  | 39 => w 37 + f * w 31 + g * w 25
  | 40 => f + b * g
  | 41 => g
  | 50 => d
  | _ => 0

theorem proj8to7_sec7to8 (w : VecN 43) : proj8to7 (sec7to8 w) = w := by
  ext i
  fin_cases i <;> simp [proj8to7, sec7to8] <;> ring

/-- Exact polynomial identity Eq. (5) for the `8 → 7` projection (`Y_8 = Y_7 (T + J) + D - d (T + J)`). -/
theorem cubic8Poly_proj8to7_eq (z : VecN 55) :
    let H := cH z (by omega)
    let T := cT z (by omega)
    let A := cA z (by omega)
    let B := cB z (by omega)
    let F0 := A + C (z 24) * X + C (z 25) * X ^ 2 + C (z 26) * X ^ 4 +
      C (z 27) * H + C (z 28) * T + C (z 29) * B
    let G0 := B + C (z 30) * X + C (z 31) * X ^ 2 + C (z 32) * X ^ 4 +
      C (z 33) * H + C (z 34) * T
    let Z := F0 * G0
    let Q0 := T + C (z 42) * X + C (z 43) * X ^ 2 + C (z 44) * X ^ 4 + C (z 45) * H
    let D := C (z 46) * X + C (z 47) * X ^ 2 + C (z 48) * X ^ 4 +
      C (z 49) * H + C (z 50) * T + C (z 51) * B + C (z 52) * A + C (z 53) * Z + C (z 54)
    cubic8Poly z = cubic7Poly (proj8to7 z) * Q0 + D - C (z 50) * Q0 := by
  dsimp only [cubic8Poly, cubic7Poly]
  have hH : cH (proj8to7 z) (by omega) = cH z (by omega) := rfl
  have hT : cT (proj8to7 z) (by omega) = cT z (by omega) := rfl
  have hA : cA (proj8to7 z) (by omega) = cA z (by omega) := rfl
  have hB : cB (proj8to7 z) (by omega) = cB z (by omega) := rfl
  rw [hH, hT, hA, hB]
  generalize cH z (by omega) = pH
  generalize cT z (by omega) = pT
  generalize cA z (by omega) = pA
  generalize cB z (by omega) = pB
  have h24 : proj8to7 z 24 = z 29 := rfl
  have h25 : proj8to7 z 25 = z 28 := rfl
  have h26 : proj8to7 z 26 = z 27 := rfl
  have h27 : proj8to7 z 27 = z 26 := rfl
  have h28 : proj8to7 z 28 = z 25 := rfl
  have h29 : proj8to7 z 29 = z 24 := rfl
  have h30 : proj8to7 z 30 = z 40 - z 29 * z 41 := rfl
  have h31 : proj8to7 z 31 = z 34 := rfl
  have h32 : proj8to7 z 32 = z 33 := rfl
  have h33 : proj8to7 z 33 = z 32 := rfl
  have h34 : proj8to7 z 34 = z 31 := rfl
  have h35 : proj8to7 z 35 = z 30 := rfl
  have h36 : proj8to7 z 36 = z 41 := rfl
  have h37 : proj8to7 z 37 = z 39 - (z 40 - z 29 * z 41) * z 34 - z 41 * z 28 := rfl
  have h38 : proj8to7 z 38 = z 38 - (z 40 - z 29 * z 41) * z 33 - z 41 * z 27 := rfl
  have h39 : proj8to7 z 39 = z 37 - (z 40 - z 29 * z 41) * z 32 - z 41 * z 26 := rfl
  have h40 : proj8to7 z 40 = z 36 - (z 40 - z 29 * z 41) * z 31 - z 41 * z 25 := rfl
  have h41 : proj8to7 z 41 = z 35 - (z 40 - z 29 * z 41) * z 30 - z 41 * z 24 := rfl
  have h42 : proj8to7 z 42 = z 50 - (z 40 - z 29 * z 41) * z 41 := rfl
  rw [h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
      h37, h38, h39, h40, h41, h42]
  simp only [map_sub, map_mul]
  ring

/-- Explicit projection `proj7to6 : VecN 43 → VecN 31` from `CUBIC-LINE.md` §2 Eq. (6)
for `κ = z 23 > 0`, `t = √κ`: `M_6 = M + t R`, `N_6 = N + t K`, `r_0 = f / κ^2`,
`u_6 = u`, `w_6 = (w + w_0) / t^3`. -/
def proj7to6 (z : VecN 43) : VecN 31 := fun i =>
  let κ := z 23
  let t := Real.sqrt κ
  match i.val with
  | 0 => z 0 | 1 => z 1 | 2 => z 2 | 3 => z 3 | 4 => z 4 | 5 => z 5 | 6 => z 6 | 7 => z 7
  | 8 => z 8 + t
  | 9 => z 9 + t * z 12
  | 10 => z 10 + t * z 13
  | 11 => z 11 + t * z 14
  | 12 => z 12 | 13 => z 13 | 14 => z 14
  | 15 => z 15 + t * z 19
  | 16 => z 16 + t * z 20
  | 17 => z 17 + t * z 21
  | 18 => z 18 + t * z 22
  | 19 => z 30 / (κ ^ 2)
  | 20 => z 25 | 21 => z 26 | 22 => z 27 | 23 => z 28 | 24 => z 29
  | 25 => z 37 / (t ^ 3)
  | 26 => z 38 / (t ^ 3)
  | 27 => z 39 / (t ^ 3)
  | 28 => z 40 / (t ^ 3)
  | 29 => z 41 / (t ^ 3)
  | _ => z 42 / (t ^ 3)

/-- Explicit section `sec6to7 : VecN 31 → VecN 43` of `proj7to6` with `κ = 1` (`t = 1`) and
all 12 free parameters `(K, b, v, g)` set to zero. -/
def sec6to7 (w : VecN 31) : VecN 43 := fun i =>
  match i.val with
  | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3 | 4 => w 4 | 5 => w 5 | 6 => w 6 | 7 => w 7
  | 8 => w 8 - 1
  | 9 => w 9 - w 12
  | 10 => w 10 - w 13
  | 11 => w 11 - w 14
  | 12 => w 12 | 13 => w 13 | 14 => w 14
  | 15 => w 15 | 16 => w 16 | 17 => w 17 | 18 => w 18
  | 23 => 1
  | 25 => w 20 | 26 => w 21 | 27 => w 22 | 28 => w 23 | 29 => w 24 | 30 => w 19
  | 37 => w 25 | 38 => w 26 | 39 => w 27 | 40 => w 28 | 41 => w 29 | 42 => w 30
  | _ => 0

theorem proj7to6_sec6to7 (w : VecN 31) : proj7to6 (sec6to7 w) = w := by
  ext i
  fin_cases i <;> dsimp [proj7to6, sec6to7] <;> simp [Real.sqrt_one]

end
end Ch6Upper.CubicLine
