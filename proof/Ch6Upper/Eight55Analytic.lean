module

public import Ch6Upper.Eight55Cert
public import Ch6Upper.Seven42Universal

/-!
# Full-Degree Universal Realization & Global Real-Analytic Weight Map for `EIGHT-55` (pp. 121–123)

Combines `Ch6Upper.Eight55Model`, `Ch6Upper.Eight55Cert`, and
`Ch6Upper.Dyadic224.analytic_inverse_of_checkWeightedCert224` to prove:
1. `eight55_analytic_inverse`: local real-analytic right inverse of `eight55Map` on
   `‖y‖_∞ ≤ 2^-59`.
2. `eight55_global_analytic_weights`: global real-analytic weight map
   `Y ↦ (s(Y), ψ(y(Y)))` on the open set `{Y : VecN 56 | Y 55 ≠ 0}` using the positive
   analytic dilation `s(Y) = 2^-59 / (1 + ∑_{i < 55} (Y_i / Y_55)^2)`, recovering the
   exact degree-55 polynomial `∑_{i < 56} Y_i X^i` via `eight55Poly` and scaling.
3. `universal_eight_55 : Spectra.Universal 8 55`.
4. `universal_nine_56 : Spectra.Universal 9 56`.
-/

@[expose] public section

namespace Ch6Upper.Eight55

open Polynomial MultiplicationBudget
open Ch6Upper.Dyadic224
set_option exponentiation.threshold 512

noncomputable section

def rho55 : ℝ := (2 : ℝ) ^ (-59 : ℤ)

private lemma listGetInt_wtInt55 (i : Fin 55) : listGetInt wtInt55 i.val = 1 := by
  fin_cases i <;> decide

/-- Local real-analytic right inverse of `eight55Map` on the `2^-59` neighborhood of `X^55`. -/
theorem eight55_analytic_inverse :
    ∃ ψ : VecN 55 → VecN 55,
      (∀ y : VecN 55, (∀ i : Fin 55, |y i| ≤ rho55) →
        (∀ i : Fin 55, |ψ y i - z0_55 i| ≤ R55) ∧
        eight55Map (ψ y) = y ∧
        AnalyticAt ℝ ψ y ∧
        Function.Bijective (fderiv ℝ eight55Map (ψ y))) := by
  have hwt1 : ∀ i : Fin 55, ((listGetInt wtInt55 i.val : ℝ) / 1) = 1 := fun i => by
    rw [listGetInt_wtInt55 i]; norm_num
  have hcert := eight55_cert_ok
  have hnormDen : (0 : Int) < 1 := by decide
  have hetaDen : (0 : Int) < 1 := by decide
  have hdefDen : (0 : Int) < 1 := by decide
  have hnormNum : (0 : Int) ≤ normNum55 := by unfold normNum55 U224; positivity
  have hetaNum : (0 : Int) ≤ etaNum55 := by unfold etaNum55; positivity
  have hdefNum : (0 : Int) ≤ defNum55 := by unfold defNum55; positivity
  have hR : 0 < R55 := by unfold R55; positivity
  have hρ : 0 ≤ rho55 := by unfold rho55; positivity
  have hc1 : (defNum55 : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) < 1 := by
    unfold defNum55 U224R
    norm_num
  have hbudget :
      (etaNum55 : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) * 1 +
      ((normNum55 : ℝ) / (((1 : Int) : ℝ) * U224R) * 1) * rho55 <
      (1 - (defNum55 : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R))) * R55 := by
    unfold etaNum55 normNum55 defNum55 U224 U224R R55 rho55
    norm_num
  have hAn : ∀ z : VecN 55,
      (∀ i : Fin 55, |z i - z0_55 i| ≤ R55 * ((listGetInt wtInt55 i.val : ℝ) / 1)) →
      AnalyticAt ℝ eight55Map z := fun z _ => eight55Map_analyticAt z
  have hCenterMem : ∀ i : Fin 55,
      (pGet centerRes55_val i.val).Mem (eight55Map z0_55 i - yStar55 i) := by
    intro i
    rw [← evalCenterRes55_eq]
    exact evalCenterRes55_sound i
  have hJacMem : ∀ z : VecN 55,
      (∀ i : Fin 55, |z i - z0_55 i| ≤ R55 * ((listGetInt wtInt55 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 55),
        (pGet (listGetRowB224 jacCols55_val k.val) p.val).Mem
          ((fderiv ℝ eight55Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hz' : ∀ i : Fin 55, |z i - z0_55 i| ≤ R55 := fun i => by
      have hi := hz i
      rw [hwt1 i, mul_one] at hi
      exact hi
    have hget : listGetRowB224 jacCols55_val k.val = jacCols55_val[k.val]'(by simp [jacCols55_val]) := by
      fin_cases k <;> rfl
    rw [hget, ← evalBoxJacCol55_eq k]
    exact evalBoxJacCol55_sound z hz' k p
  obtain ⟨ρ', ψ, hρ', hψ⟩ := analytic_inverse_of_checkWeightedCert224
    eight55Map z0_55 yStar55 Amat55 centerRes55_val jacCols55_val wtInt55 1 R55 rho55
    normNum55 1 etaNum55 1 defNum55 1
    hcert one_pos hnormDen hetaDen hdefDen hnormNum hetaNum hdefNum hR hρ hc1 hbudget
    hAn hCenterMem hJacMem
  refine ⟨ψ, fun y hy => ?_⟩
  have hy' : ∀ j : Fin 55, |y j - yStar55 j| < ρ' := fun j => by
    simpa [yStar55] using lt_of_le_of_lt (hy j) hρ'
  obtain ⟨hstay, hmap, _, hbij, han⟩ := hψ y hy'
  refine ⟨fun i => ?_, hmap, han, hbij⟩
  have hi := (hstay i).le
  rw [hwt1 i, mul_one] at hi
  exact hi

/-- Positive analytic dilation scale `s(Y) = 2^-59 / (1 + ∑_{i < 55} (Y_i / Y_55)^2)`. -/
def dilationScale55 (Y : VecN 56) : ℝ :=
  rho55 / (1 + ∑ i : Fin 55, (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2)

/-- Dilated monic target coordinates `y_i(Y) = s(Y)^(55 - i) * (Y_i / Y_55)` for `i < 55`. -/
def dilatedTarget55 (Y : VecN 56) : VecN 55 :=
  fun i => (dilationScale55 Y) ^ (55 - i.val) * (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩)

lemma dilationScale55_pos (Y : VecN 56) : 0 < dilationScale55 Y := by
  unfold dilationScale55
  apply div_pos
  · unfold rho55; positivity
  · have hsum : 0 ≤ ∑ i : Fin 55, (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

lemma dilationScale55_le_rho55 (Y : VecN 56) : dilationScale55 Y ≤ rho55 := by
  unfold dilationScale55
  have hsum : 0 ≤ ∑ i : Fin 55, (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hden : 1 ≤ 1 + ∑ i : Fin 55, (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 := by linarith
  exact div_le_self (by unfold rho55; positivity) hden

lemma dilationScale55_analyticAt {Y : VecN 56} (hY : Y ⟨55, by omega⟩ ≠ 0) :
    AnalyticAt ℝ dilationScale55 Y := by
  have hc : ∀ j : Fin 56, AnalyticAt ℝ (fun W : VecN 56 => W j) Y :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 56 => ℝ) j).analyticAt Y
  have hden_an : AnalyticAt ℝ
      (fun W : VecN 56 => 1 + ∑ i : Fin 55, (W ⟨i.val, by omega⟩ / W ⟨55, by omega⟩) ^ 2) Y := by
    refine analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_)
    exact ((hc ⟨i.val, by omega⟩).div (hc ⟨55, by omega⟩) hY).pow 2
  have hden_ne : 1 + ∑ i : Fin 55, (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 ≠ 0 := by
    have hsum : 0 ≤ ∑ i : Fin 55, (Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  exact analyticAt_const.div hden_an hden_ne

lemma dilatedTarget55_analyticAt {Y : VecN 56} (hY : Y ⟨55, by omega⟩ ≠ 0) :
    AnalyticAt ℝ dilatedTarget55 Y := by
  have hc : ∀ j : Fin 56, AnalyticAt ℝ (fun W : VecN 56 => W j) Y :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 56 => ℝ) j).analyticAt Y
  have hs := dilationScale55_analyticAt hY
  have heq : dilatedTarget55 = fun W => ∑ i : Fin 55, (dilatedTarget55 W i) • (Pi.single i (1 : ℝ) : VecN 55) := by
    funext W; ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun W : VecN 56 => dilatedTarget55 W i) Y :=
    (hs.pow (55 - i.val)).mul ((hc ⟨i.val, by omega⟩).div (hc ⟨55, by omega⟩) hY)
  exact hi.smul analyticAt_const

lemma dilatedTarget55_bound (Y : VecN 56) (i : Fin 55) :
    |dilatedTarget55 Y i| ≤ rho55 := by
  unfold dilatedTarget55
  set s := dilationScale55 Y
  set q := Y ⟨i.val, by omega⟩ / Y ⟨55, by omega⟩
  have hs_pos : 0 < s := dilationScale55_pos Y
  have hs_le1 : s ≤ 1 := (dilationScale55_le_rho55 Y).trans (by unfold rho55; norm_num)
  have hpow_le : s ^ (55 - i.val) ≤ s := by
    have h1 : 1 ≤ 55 - i.val := by omega
    calc s ^ (55 - i.val) ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le hs_le1 h1
      _ = s := pow_one s
  have hq_le : |q| ≤ 1 + ∑ j : Fin 55, (Y ⟨j.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 := by
    have hsq_le : q ^ 2 ≤ ∑ j : Fin 55, (Y ⟨j.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 55 => (Y ⟨j.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : |q| ≤ 1 + q ^ 2 := by
      have : 0 ≤ (|q| - 1) ^ 2 := sq_nonneg _
      have hq2 : |q| ^ 2 = q ^ 2 := sq_abs q
      nlinarith
    linarith
  have hden_pos : 0 < 1 + ∑ j : Fin 55, (Y ⟨j.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 := by
    have hsum : 0 ≤ ∑ j : Fin 55, (Y ⟨j.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  rw [abs_mul, abs_of_pos (pow_pos hs_pos _)]
  calc s ^ (55 - i.val) * |q|
      ≤ s * |q| := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg q)
    _ ≤ s * (1 + ∑ j : Fin 55, (Y ⟨j.val, by omega⟩ / Y ⟨55, by omega⟩) ^ 2) :=
        mul_le_mul_of_nonneg_left hq_le hs_pos.le
    _ = rho55 := by
        dsimp only [s, dilationScale55]
        exact div_mul_cancel₀ rho55 hden_pos.ne'

/-- Global real-analytic weight map on `{Y : VecN 56 | Y 55 ≠ 0}`:
for every degree-55 polynomial `∑_{i<56} Y_i X^i` with `Y_55 ≠ 0`, `z(Y) = ψ(dilatedTarget55 Y)`
is real-analytic at `Y`, stays in the certified `2^-40` box around `z0_55`, and satisfies
`(Y_55 / s(Y)^55) * (eight55Poly (z Y)).comp (C (s Y) * X) = ∑_{i<56} C (Y i) * X^i`. -/
theorem eight55_global_analytic_weights :
    ∃ zMap : VecN 56 → VecN 55,
      ∀ Y : VecN 56, Y ⟨55, by omega⟩ ≠ 0 →
        AnalyticAt ℝ zMap Y ∧
        (∀ i : Fin 55, |zMap Y i - z0_55 i| ≤ R55) ∧
        C (Y ⟨55, by omega⟩ / (dilationScale55 Y) ^ 55) *
          (eight55Poly (zMap Y)).comp (C (dilationScale55 Y) * X) =
          ∑ i : Fin 56, C (Y i) * X ^ i.val := by
  obtain ⟨ψ, hψ⟩ := eight55_analytic_inverse
  refine ⟨fun Y => ψ (dilatedTarget55 Y), fun Y hY => ?_⟩
  obtain ⟨hstay, hmap, hψ_an, _⟩ := hψ (dilatedTarget55 Y) (dilatedTarget55_bound Y)
  refine ⟨hψ_an.comp (dilatedTarget55_analyticAt hY), hstay, ?_⟩
  set s := dilationScale55 Y
  have hs_ne : s ≠ 0 := (dilationScale55_pos Y).ne'
  ext k
  rw [coeff_C_mul]
  have hcomp : ((eight55Poly (ψ (dilatedTarget55 Y))).comp (C s * X)).coeff k =
      (eight55Poly (ψ (dilatedTarget55 Y))).coeff k * s ^ k := by
    have hmul : C s * (X : ℝ[X]) = s • X := by rw [Algebra.smul_def]; rfl
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    have hms : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]), (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
      fun s f => by simp
    rw [hms]
    have hterm : ∀ i ∈ (eight55Poly (ψ (dilatedTarget55 Y))).support,
        (C ((eight55Poly (ψ (dilatedTarget55 Y))).coeff i) * (C s * X) ^ i).coeff k =
          if k = i then (eight55Poly (ψ (dilatedTarget55 Y))).coeff i * s ^ i else 0 := by
      intro i _
      rw [mul_pow, ← C_pow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
      by_cases hki : k = i <;> simp [hki]
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ∈ (eight55Poly (ψ (dilatedTarget55 Y))).support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro hnk; exact absurd hk hnk
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hk, zero_mul]
      · intro i hi
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp [hki]
  have hms56 : (∑ i : Fin 56, C (Y i) * X ^ i.val).coeff k = ∑ i : Fin 56, (C (Y i) * X ^ i.val).coeff k := by
    simp
  rw [hcomp, hms56]
  by_cases hk55 : k < 55
  · have hcoeff : (eight55Poly (ψ (dilatedTarget55 Y))).coeff k = dilatedTarget55 Y ⟨k, hk55⟩ := by
      have := congrFun hmap ⟨k, hk55⟩
      simpa [eight55Map] using this
    rw [hcoeff]
    dsimp only [dilatedTarget55]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one]
      have hpow : s ^ (55 - k) * s ^ k = s ^ 55 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hs55 : s ^ 55 ≠ 0 := pow_ne_zero 55 hs_ne
      field_simp [hs55, hY]
      calc (dilationScale55 Y) ^ (55 - k) * Y ⟨k, by omega⟩ * s ^ k
          = (s ^ (55 - k) * s ^ k) * Y ⟨k, by omega⟩ := by ring
        _ = s ^ 55 * Y ⟨k, by omega⟩ := by rw [hpow]
    · intro i _ hik
      have hne : k ≠ i.val := fun h => hik (Fin.ext h.symm)
      simp [coeff_C_mul, coeff_X_pow, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · by_cases hk55eq : k = 55
    · subst hk55eq
      rw [eight55Poly_coeff_55]
      rw [Finset.sum_eq_single ⟨55, by omega⟩]
      · simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one, one_mul]
        exact div_mul_cancel₀ (Y ⟨55, by omega⟩) (pow_ne_zero 55 hs_ne)
      · intro i _ hik
        have hne : 55 ≠ i.val := fun h => hik (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hkgt : 55 < k := by omega
      have h0 : (eight55Poly (ψ (dilatedTarget55 Y))).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt ((eight55Poly_natDegree_le _).trans_lt hkgt)
      rw [h0, zero_mul, mul_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ i.val := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]

private lemma computes_mono {V W : Space ℝ} {m : ℕ} {p : ℝ[X]}
    (hVW : V ≤ W) (h : Computes V m p) : Computes W m p := by
  induction h generalizing W with
  | finish hp => exact Computes.finish (hVW hp)
  | gate hf hg _ ih =>
    exact Computes.gate (hVW hf) (hVW hg) (ih (sup_le_sup_right hVW _))

private lemma computes_smul {V : Space ℝ} {m : ℕ} {p : ℝ[X]} (c : ℝ)
    (h : Computes V m p) : Computes V m (c • p) := by
  induction h with
  | @finish V p hp => exact Computes.finish (V.smul_mem c hp)
  | gate hf hg _ ih => exact Computes.gate hf hg ih

private lemma computes_comp_C_mul_X {s : ℝ} {V : Space ℝ} {m : ℕ} {p : ℝ[X]}
    (h : Computes V m p) :
    Computes (V.map (Polynomial.aeval (C s * X)).toLinearMap) m (p.comp (C s * X)) := by
  induction h with
  | finish hp =>
    refine Computes.finish ?_
    refine ⟨_, hp, ?_⟩
    simp only [AlgHom.toLinearMap_apply, Polynomial.aeval_def, Polynomial.comp]
    rfl
  | @gate V m p f g hf hg _ ih =>
    have hf' : (Polynomial.aeval (C s * X)) f ∈ V.map (Polynomial.aeval (C s * X)).toLinearMap :=
      ⟨f, hf, rfl⟩
    have hg' : (Polynomial.aeval (C s * X)) g ∈ V.map (Polynomial.aeval (C s * X)).toLinearMap :=
      ⟨g, hg, rfl⟩
    refine Computes.gate hf' hg' ?_
    have hsup : (V ⊔ Submodule.span ℝ {f * g}).map (Polynomial.aeval (C s * X)).toLinearMap ≤
        V.map (Polynomial.aeval (C s * X)).toLinearMap ⊔
          Submodule.span ℝ {(Polynomial.aeval (C s * X)) f * (Polynomial.aeval (C s * X)) g} := by
      rw [Submodule.map_sup, Submodule.map_span]
      refine sup_le_sup_left ?_ _
      rw [Set.image_singleton, AlgHom.toLinearMap_apply, map_mul]
    exact computes_mono hsup ih

private lemma computes_scale_comp {c s : ℝ} {m : ℕ} {p : ℝ[X]}
    (h : Computes (inputs ℝ) m p) :
    Computes (inputs ℝ) m (C c * p.comp (C s * X)) := by
  have hmap : (inputs ℝ).map (Polynomial.aeval (C s * X)).toLinearMap ≤ inputs ℝ := by
    rw [inputs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · simp only [AlgHom.toLinearMap_apply, map_one]
      exact Submodule.subset_span (by simp)
    · simp only [AlgHom.toLinearMap_apply, aeval_X]
      rw [show C s * (X : ℝ[X]) = s • X by rw [Algebra.smul_def]; rfl]
      exact (inputs ℝ).smul_mem s (Submodule.subset_span (by simp))
  have h1 : Computes (inputs ℝ) m (p.comp (C s * X)) :=
    computes_mono hmap (computes_comp_C_mul_X h)
  have hsmul : C c * p.comp (C s * X) = c • p.comp (C s * X) := by
    rw [Algebra.smul_def]; rfl
  rw [hsmul]
  exact computes_smul c h1

private lemma computes_mul_X_add_C {m : ℕ} {q : ℝ[X]} (c0 : ℝ)
    (hq : Computes (inputs ℝ) m q) :
    Computes (inputs ℝ) (m + 1) (q * X + C c0) := by
  have hX : (X : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have h1 : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  have aux : ∀ {V : Space ℝ} {k : ℕ} {r : ℝ[X]},
      (1 : ℝ[X]) ∈ V → (X : ℝ[X]) ∈ V → Computes V k r →
      Computes V (k + 1) (r * X + C c0) := by
    intro V k r h1V hXV hr
    induction hr with
    | @finish V r hrV =>
      refine Computes.gate hrV hXV ?_
      refine Computes.finish ?_
      have hmul : r * X ∈ V ⊔ Submodule.span ℝ {r * X} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self (r * X))
      have hc0 : C c0 ∈ V ⊔ Submodule.span ℝ {r * X} := by
        rw [show C c0 = c0 • (1 : ℝ[X]) by rw [Algebra.smul_def, mul_one]; rfl]
        exact Submodule.mem_sup_left (V.smul_mem c0 h1V)
      exact Submodule.add_mem _ hmul hc0
    | gate hf hg _ ih =>
      exact Computes.gate hf hg (ih (Submodule.mem_sup_left h1V) (Submodule.mem_sup_left hXV))
  exact aux h1 hX hq

/-- Eight multiplications compute every real univariate polynomial of exact degree `55`. -/
theorem universal_eight_55 : Spectra.Universal 8 55 := by
  obtain ⟨zMap, hzMap⟩ := eight55_global_analytic_weights
  intro p hp_deg
  let Y : VecN 56 := fun i => p.coeff i.val
  have hp_ne : p ≠ 0 := by intro h0; subst h0; simp at hp_deg
  have hY55 : Y ⟨55, by omega⟩ ≠ 0 := by
    dsimp only [Y]; rw [← hp_deg]; exact leadingCoeff_ne_zero.mpr hp_ne
  obtain ⟨_, _, heq⟩ := hzMap Y hY55
  have hp_sum : p = ∑ i : Fin 56, C (Y i) * X ^ i.val := by
    ext k
    have hms56 : (∑ i : Fin 56, C (Y i) * X ^ i.val).coeff k = ∑ i : Fin 56, (C (Y i) * X ^ i.val).coeff k := by
      simp
    rw [hms56]
    by_cases hk : k < 56
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Y, coeff_C_mul, coeff_X_pow]
      · intro i _ hik
        have hne : k ≠ i.val := fun h => hik (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ i.val := by omega
      simp [coeff_C_mul, coeff_X_pow, hne]
  rw [hp_sum, ← heq]
  exact computes_scale_comp (eight55Poly_computes (zMap Y))

/-- Nine multiplications compute every real univariate polynomial of exact degree `56`. -/
theorem universal_nine_56 : Spectra.Universal 9 56 := by
  intro p hp_deg
  let q : ℝ[X] := p.divX
  have hq_eq : p = q * X + C (p.coeff 0) := by
    simpa [q] using (Polynomial.divX_mul_X_add p).symm
  have hq_deg : q.natDegree = 55 := by
    have hq_ne : q ≠ 0 := by
      intro hq0
      have h0 : p.natDegree = 0 := by
        rw [hq_eq, hq0, zero_mul, zero_add, natDegree_C]
      omega
    have h1 : (q * X).natDegree = q.natDegree + 1 := by
      rw [natDegree_mul hq_ne X_ne_zero, natDegree_X]
    have h2 : (q * X + C (p.coeff 0)).natDegree = (q * X).natDegree := by
      refine natDegree_add_eq_left_of_natDegree_lt ?_
      rw [natDegree_C, h1]; omega
    rw [← hq_eq, hp_deg] at h2
    omega
  rw [hq_eq]
  exact computes_mul_X_add_C (p.coeff 0) (universal_eight_55 q hq_deg)

end

end Ch6Upper.Eight55
