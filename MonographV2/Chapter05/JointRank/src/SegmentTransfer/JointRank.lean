import SegmentTransfer.ScheduleBuild
import SegmentTransfer.TemplateVerify

/-!
# Joint Rank & Full-Rank Transfer (`SEGMENT-TRANSFER`, pp. 114–115)

Proves that for any verified template certificate `TemplateCert i` and sufficiently large `m`
with `Setup m i`, `TemplateDegOK i spec`, and `depth m ≤ S m`, there exist concrete parameters
`α β η : ℝ` such that the circuit constructed by `build_circuit` satisfies
`Circuit.Regular (R m i) _ .eps outPoly`, and hence `Segment.Wired m` via `Regular.reindex`.

Structure:
1. `diagBasis` coefficient formula & `compXpow` helpers.
2. Exact `evalV` / `evalG` reduction of `tmplReg` at `θ_l = 1`, `θ_{l'} = 0`.
3. Disjointness of all occupied intervals (`free`, `actual`, `gap`, `top`).
4. Polynomial `η`-rescaling via `exists_ne_zero_det_ne_zero` → `Full .eps (coefficients (R m i) outPoly)`.
5. `wired_of_cert : TemplateCert i → Setup m i → TemplateDegOK i spec → Segment.Wired m`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.BudgetAsymptotics.Segment
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateCore
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.TemplateVerify
open Polynomial

noncomputable section

/-! ## Local Tangent & Polynomial Helpers -/

private lemma jr_coeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (d : ℕ) :
    (∑ a ∈ s, f a).coeff d = ∑ a ∈ s, (f a).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma jr_tangent_zero {σ : Type*} [Fintype σ] (v : Point σ) :
    tangent (0 : (Param σ)[X]) v = 0 := by
  ext d; simp [coeff_tangent, slope_zero]

private lemma jr_tangent_sum {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    (f : ι → (Param σ)[X]) (v : Point σ) :
    tangent (∑ a ∈ s, f a) v = ∑ a ∈ s, tangent (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact jr_tangent_zero v
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tangent_add, ih]

private lemma jr_tangent_fixed_mul {σ : Type*} [Fintype σ] (p : ℝ[X]) (Q : (Param σ)[X])
    (v : Point σ) :
    tangent (p.map MvPolynomial.C * Q) v = p * tangent Q v := by
  rw [tangent_mul, baseVal_map_C, tangent_map_C, mul_zero, add_zero]

private lemma jr_tangent_smul_X {σ : Type*} [Fintype σ] (e : σ) (Q : (Param σ)[X])
    (v : Point σ) :
    tangent ((MvPolynomial.X e : Param σ) • Q) v = C (v e) * baseVal Q := by
  rw [smul_eq_C_mul, tangent_mul]
  have hbC : baseVal (C (MvPolynomial.X e : Param σ)) = 0 := by
    ext d; simp [coeff_baseVal, coeff_C]; split_ifs <;> simp
  have htC : tangent (C (MvPolynomial.X e : Param σ)) v = C (v e) := by
    ext d; simp [coeff_tangent, coeff_C]; split_ifs <;> simp [slope_X, slope_zero]
  rw [hbC, htC, zero_mul, zero_add, mul_comm]

private lemma jr_tangent_X_pow {σ : Type*} [Fintype σ] (e : ℕ) (v : Point σ) :
    tangent ((X : (Param σ)[X]) ^ e) v = 0 := by
  have h : (X : (Param σ)[X]) ^ e = ((X : ℝ[X]) ^ e).map MvPolynomial.C := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  rw [h, tangent_map_C]

private lemma jr_compXpow_add (p q : ℝ[X]) (M : ℕ) :
    compXpow (p + q) M = compXpow p M + compXpow q M := by
  unfold compXpow; exact Polynomial.add_comp

private lemma jr_compXpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (M : ℕ) :
    compXpow (∑ a ∈ s, f a) M = ∑ a ∈ s, compXpow (f a) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compXpow]
  | @insert a s ha ih => rw [Finset.sum_insert ha, jr_compXpow_add, ih, Finset.sum_insert ha]

private lemma jr_compXpow_mul (p q : ℝ[X]) (M : ℕ) :
    compXpow (p * q) M = compXpow p M * compXpow q M := by
  unfold compXpow; exact (Polynomial.mul_comp (p := p) (q := q) (r := X ^ M))

private lemma jr_compXpow_C (c : ℝ) (M : ℕ) :
    compXpow (C c) M = C c := by
  unfold compXpow; exact Polynomial.C_comp

private lemma jr_compXpow_zero (M : ℕ) :
    compXpow (0 : ℝ[X]) M = 0 := by
  unfold compXpow; exact Polynomial.zero_comp

/-! ## Section 1: `diagBasis` Coefficient Formula & `compXpow` Helpers -/

lemma coeff_compXpow_mul (p : ℝ[X]) {M : ℕ} (hM : 0 < M) (s d : ℕ) :
    (X ^ s * compXpow p M).coeff d =
      if s ≤ d ∧ M ∣ (d - s) then p.coeff ((d - s) / M) else 0 := by
  by_cases hs : s ≤ d
  · rw [coeff_X_pow_mul', ite_eq_left hs]
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [jr_compXpow_add, coeff_add, ihp, ihq, coeff_add]
      split_ifs <;> ring
    | monomial k c =>
      have hm : compXpow (monomial k c) M = C c * X ^ (M * k) := by
        unfold compXpow
        rw [monomial_comp, ← pow_mul]
      rw [hm, coeff_C_mul, coeff_X_pow]
      by_cases hdiv : M ∣ (d - s)
      · obtain ⟨q, hq⟩ := hdiv
        have hdiv' : M ∣ d - s := ⟨q, hq⟩
        have hrhs : (if s ≤ d ∧ M ∣ d - s then (monomial k c).coeff ((d - s) / M) else 0) =
            (if k = q then c else 0) := by
          rw [ite_eq_left ⟨hs, hdiv'⟩, hq, Nat.mul_div_cancel_left q hM, coeff_monomial, Finsupp.single_apply]; simp [eq_comm]
        rw [hrhs]
        by_cases hqk : k = q
        · subst hqk; simp [hq]
        · have hne : d - s ≠ M * k := fun h => hqk (Nat.eq_of_mul_eq_mul_left hM (h.symm.trans hq))
          rw [ite_eq_right hne, mul_zero, ite_eq_right hqk]
      · have hne : d - s ≠ M * k := fun h => hdiv ⟨k, h⟩
        rw [ite_eq_right hne, mul_zero, ite_eq_right (fun h => hdiv h.2)]
  · rw [coeff_X_pow_mul', ite_eq_right hs, ite_eq_right (fun h => hs h.1)]

lemma baseVal_diagBasis (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (j : ℕ) :
    baseVal (diagBasis m i spec j) =
      ∑ l' ∈ Finset.range (repeats m i), (X : ℝ[X]) ^ (j * repeats m i + l') := by
  unfold diagBasis baseVal
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, ← pow_mul, mul_comm (repeats m i) j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Polynomial.map_pow, Polynomial.map_X, ← pow_add]

lemma coeff_baseVal_diagBasis (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (j d : ℕ) :
    (baseVal (diagBasis m i spec j)).coeff d =
      if j * repeats m i ≤ d ∧ d < (j + 1) * repeats m i then 1 else 0 := by
  rw [baseVal_diagBasis, jr_coeff_sum]
  simp_rw [coeff_X_pow]
  by_cases h : j * repeats m i ≤ d ∧ d < (j + 1) * repeats m i
  · rw [ite_eq_left h]
    have hmem : d - j * repeats m i ∈ Finset.range (repeats m i) := by
      rw [Finset.mem_range]
      have : (j + 1) * repeats m i = j * repeats m i + repeats m i := by ring
      omega
    rw [Finset.sum_eq_single (d - j * repeats m i)]
    · rw [ite_eq_left (by omega)]
    · intro l' _ hne
      rw [ite_eq_right (by omega)]
    · intro habs; exact absurd hmem habs
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun l' hl' => ?_
    rw [Finset.mem_range] at hl'
    rw [ite_eq_right]
    have : (j + 1) * repeats m i = j * repeats m i + repeats m i := by ring
    omega

/-! ## Section 2: `evalV` / `evalG` Reduction of `tmplReg` -/

lemma tmplA_one (m : ℕ) (i : Fin 8) (spec : TemplateSpec) {α β : ℝ} {l : ℕ}
    (hθ : theta α β l = 1) (k : ℕ) :
    tmplA m i spec α β l k = compXpow (polyOfList (spec.srcGates.getD k ⟨0, [], [], [], []⟩).A1) (M₀ m i) := by
  unfold tmplA; simp [hθ]

lemma tmplD_one (m : ℕ) (i : Fin 8) (spec : TemplateSpec) {α β : ℝ} {l : ℕ}
    (hθ : theta α β l = 1) (k : ℕ) :
    tmplD m i spec α β l k = compXpow (polyOfList (spec.srcGates.getD k ⟨0, [], [], [], []⟩).A2) (M₀ m i) := by
  unfold tmplD; simp [hθ]

lemma tmplA_zero (m : ℕ) (i : Fin 8) (spec : TemplateSpec) {α β : ℝ} {l : ℕ}
    (hθ : theta α β l = 0) (k : ℕ) :
    tmplA m i spec α β l k = compXpow (polyOfList (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).D1) (M₀ m i) := by
  unfold tmplA; simp [hθ]

lemma tmplD_zero (m : ℕ) (i : Fin 8) (spec : TemplateSpec) {α β : ℝ} {l : ℕ}
    (hθ : theta α β l = 0) (k : ℕ) :
    tmplD m i spec α β l k = compXpow (polyOfList (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).D2) (M₀ m i) := by
  unfold tmplD; simp [hθ]

/-- When `θ_l = 1`, `baseVal (tmplReg idx l inst)` equals `X^{l + inst*M} * (evalV spec idx)(X^{M₀})`. -/
lemma baseVal_tmplReg_eq_evalV {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hwf : specWellFormed spec) {α β : ℝ} {l : Fin (repeats m i)} (hθ : theta α β l.val = 1)
    (inst : Fin (J m i)) (idx : ℕ) (hidx : idx < spec.N) :
    baseVal (tmplReg m i spec α β idx l inst) =
      X ^ (l.val + inst.val * repeats m i) * compXpow (evalV (R := ℝ) spec idx) (M₀ m i) := by
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    unfold tmplReg
    rw [evalV]
    by_cases hw0 : idx < spec.w 0
    · simp only [hw0, ↓reduceIte, baseVal, Polynomial.map_pow, Polynomial.map_X, compXpow,
        X_pow_comp, ← pow_mul]
      rw [← pow_add]; congr 1; ring
    · simp only [hw0, ↓reduceIte]
      have hk : idx - spec.w 0 < spec.srcGates.size := by have := hwf.1; omega
      simp only [hk, ↓reduceDIte]
      set k := idx - spec.w 0
      set sg := spec.srcGates[k]
      have hnPrev : sg.nPrev ≤ idx := by
        have hnp : (spec.srcGates[idx - spec.w 0]).nPrev ≤ spec.w 0 + (idx - spec.w 0) := hwf.2.2.1 (idx - spec.w 0) hk
        simpa [sg, k, Nat.add_sub_cancel' (le_of_not_gt hw0)] using hnp
      simp only [hnPrev, ↓reduceIte]
      rw [baseVal_corrected, baseVal_map_C, baseVal_map_C,
          tmplA_one m i spec hθ k, tmplD_one m i spec hθ k]
      have hsg_eq : spec.srcGates.getD k ⟨0, [], [], [], []⟩ = sg := by
        simp [Array.getD, hk, sg]
      rw [hsg_eq]
      have hsum1 : baseVal
          ((∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * ((sg.a1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           ∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0) =
          X ^ (l.val + inst.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then C ((sg.a1.getD t 0 : ℕ) : ℝ) * evalV (R := ℝ) spec t else 0) (M₀ m i) := by
        rw [baseVal_add, baseVal_add]
        have hzero2 : baseVal (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
            if ht : t < idx then
              C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b1.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst
            else 0) = 0 := by
          unfold baseVal; rw [Polynomial.map_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs <;> simp [hθ]
        have hzero3 : baseVal (∑ t : Fin spec.N,
            if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else 0) = 0 := by
          unfold baseVal; rw [Polynomial.map_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs
          · rw [Polynomial.map_sum]
            refine Finset.sum_eq_zero fun _ _ => ?_
            rw [Polynomial.map_sum]
            exact Finset.sum_eq_zero fun _ _ => baseVal_smul_X_eq_zero _ _
          · simp
        rw [hzero2, hzero3, add_zero, add_zero, jr_compXpow_sum, Finset.mul_sum]
        unfold baseVal; rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with ht
        · rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C, hθ, one_mul]
          change C _ * baseVal (tmplReg m i spec α β t l inst) = _
          rw [ih t ht (lt_trans ht hidx), jr_compXpow_mul, jr_compXpow_C]
          ring
        · simp [jr_compXpow_zero]
      have hsum2 : baseVal
          ((∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * ((sg.a2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           ∑ t : Fin spec.N,
              if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
                ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l' inst'
              else 0) =
          X ^ (l.val + inst.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range sg.nPrev,
              if ht : t < idx then C ((sg.a2.getD t 0 : ℕ) : ℝ) * evalV (R := ℝ) spec t else 0) (M₀ m i) := by
        rw [baseVal_add, baseVal_add]
        have hzero2 : baseVal (∑ t ∈ Finset.range (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev,
            if ht : t < idx then
              C (MvPolynomial.C ((1 - theta α β l.val) * (((spec.tgtGates.getD k ⟨0, [], [], [], []⟩).b2.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst
            else 0) = 0 := by
          unfold baseVal; rw [Polynomial.map_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs <;> simp [hθ]
        have hzero3 : baseVal (∑ t : Fin spec.N,
            if ht : t.val < (spec.tgtGates.getD k ⟨0, [], [], [], []⟩).nPrev ∧ t.val < idx then
              ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i),
                (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l' inst'
            else 0) = 0 := by
          unfold baseVal; rw [Polynomial.map_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs
          · rw [Polynomial.map_sum]
            refine Finset.sum_eq_zero fun _ _ => ?_
            rw [Polynomial.map_sum]
            exact Finset.sum_eq_zero fun _ _ => baseVal_smul_X_eq_zero _ _
          · simp
        rw [hzero2, hzero3, add_zero, add_zero, jr_compXpow_sum, Finset.mul_sum]
        unfold baseVal; rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with ht
        · rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C, hθ, one_mul]
          change C _ * baseVal (tmplReg m i spec α β t l inst) = _
          rw [ih t ht (lt_trans ht hidx), jr_compXpow_mul, jr_compXpow_C]
          ring
        · simp [jr_compXpow_zero]
      rw [hsum1, hsum2, jr_compXpow_add, jr_compXpow_mul, jr_compXpow_mul]
      ring

/-- Point selector that turns on ONLY `tmpl1/tmpl2` from copy-instance `(l', inst')` into `(l, inst)`. -/
def tmplOffDiagVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (l l' : Fin (repeats m i)) (inst inst' : Fin (J m i))
    (μ1 μ2 : ℕ → ℕ → ℝ) : Point (ParamIdx m i spec)
  | .tmpl1 l₀ i₀ k l₁ i₁ t =>
      if l₀ = l ∧ i₀ = inst ∧ l₁ = l' ∧ i₁ = inst' then μ1 k.val t.val else 0
  | .tmpl2 l₀ i₀ k l₁ i₁ t =>
      if l₀ = l ∧ i₀ = inst ∧ l₁ = l' ∧ i₁ = inst' then μ2 k.val t.val else 0
  | _ => 0

set_option maxHeartbeats 800000 in
/-- When `θ_l = 0` and `θ_{l'} = 1`, the tangent of `tmplReg idx l inst` along
`tmplOffDiagVec l l' inst inst' μ1 μ2` equals `X^{l' + inst'*M} * (evalG spec μ1 μ2 idx)(X^{M₀})`. -/
lemma tangent_tmplReg_eq_evalG {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hwf : specWellFormed spec) {α β : ℝ}
    {l l' : Fin (repeats m i)} (hθl : theta α β l.val = 0) (hθl' : theta α β l'.val = 1)
    (inst inst' : Fin (J m i)) (μ1 μ2 : ℕ → ℕ → ℝ)
    (idx : ℕ) (hidx : idx < spec.N) :
    tangent (tmplReg m i spec α β idx l inst) (tmplOffDiagVec m i spec l l' inst inst' μ1 μ2) =
      X ^ (l'.val + inst'.val * repeats m i) * compXpow (evalG (R := ℝ) spec μ1 μ2 idx) (M₀ m i) := by
  set v := tmplOffDiagVec m i spec l l' inst inst' μ1 μ2
  have hveps : v .eps = 0 := rfl
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    unfold tmplReg
    rw [evalG]
    by_cases hw0 : idx < spec.w 0
    · simp only [hw0, ↓reduceIte, jr_tangent_X_pow, jr_compXpow_zero, mul_zero]
    · simp only [hw0, ↓reduceIte]
      have hk : idx - spec.w 0 < spec.srcGates.size := by have := hwf.1; omega
      have hkt : idx - spec.w 0 < spec.tgtGates.size := by rw [hwf.2.1]; exact hk
      simp only [hk, hkt, ↓reduceDIte]
      set k := idx - spec.w 0
      set tg := spec.tgtGates[k]
      have htg_eq : spec.tgtGates.getD k ⟨0, [], [], [], []⟩ = tg := by
        simp [Array.getD, hkt, tg]
      have hnPrev : tg.nPrev ≤ idx := by
        have hnp : (spec.tgtGates[idx - spec.w 0]).nPrev ≤ spec.w 0 + (idx - spec.w 0) := hwf.2.2.2.1 (idx - spec.w 0) hkt
        simpa [tg, k, Nat.add_sub_cancel' (le_of_not_gt hw0)] using hnp
      simp only [hnPrev, ↓reduceIte]
      rw [tangent_corrected_fixed _ _ _ _ hveps,
          tmplA_zero m i spec hθl k, tmplD_zero m i spec hθl k, htg_eq]
      have htanF : tangent
          ((∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b1.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           ∑ t : Fin spec.N,
              if ht : t.val < tg.nPrev ∧ t.val < idx then
                ∑ l₁ : Fin (repeats m i), ∑ i₁ : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l₁ i₁ t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l₁ i₁
              else 0) v =
          X ^ (l'.val + inst'.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then
                C ((tg.b1.getD t 0 : ℕ) : ℝ) * evalG (R := ℝ) spec μ1 μ2 t +
                  C (μ1 k t) * evalV (R := ℝ) spec t
              else 0) (M₀ m i) := by
        rw [tangent_add, tangent_add]
        have hz1 : tangent (∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
            if ht : t < idx then
              C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a1.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst
            else 0) v = 0 := by
          rw [jr_tangent_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs <;> simp [hθl, jr_tangent_zero]
        rw [hz1, zero_add]
        have hpart2 : tangent (∑ t ∈ Finset.range tg.nPrev,
            if ht : t < idx then
              C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b1.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst
            else 0) v =
          X ^ (l'.val + inst'.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then C ((tg.b1.getD t 0 : ℕ) : ℝ) * evalG (R := ℝ) spec μ1 μ2 t else 0) (M₀ m i) := by
          rw [jr_tangent_sum, jr_compXpow_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with ht
          · rw [show C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b1.getD t 0 : ℕ) : ℝ))) =
                  (C ((1 - theta α β l.val) * ((tg.b1.getD t 0 : ℕ) : ℝ)) : ℝ[X]).map MvPolynomial.C by simp,
                jr_tangent_fixed_mul, hθl, sub_zero, one_mul, ih t ht (lt_trans ht hidx),
                jr_compXpow_mul, jr_compXpow_C]
            ring
          · simp [jr_tangent_zero, jr_compXpow_zero]
        have hpart3 : tangent (∑ t : Fin spec.N,
            if ht : t.val < tg.nPrev ∧ t.val < idx then
              ∑ l₁ : Fin (repeats m i), ∑ i₁ : Fin (J m i),
                (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l₁ i₁ t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l₁ i₁
            else 0) v =
          X ^ (l'.val + inst'.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then C (μ1 k t) * evalV (R := ℝ) spec t else 0) (M₀ m i) := by
          rw [jr_tangent_sum, jr_compXpow_sum, Finset.mul_sum]
          have hsub : ∀ t : Fin spec.N,
              tangent (if ht : t.val < tg.nPrev ∧ t.val < idx then
                ∑ l₁ : Fin (repeats m i), ∑ i₁ : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l₁ i₁ t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l₁ i₁
              else 0) v =
              if t.val < tg.nPrev ∧ t.val < idx then
                X ^ (l'.val + inst'.val * repeats m i) * (C (μ1 k t.val) * compXpow (evalV (R := ℝ) spec t.val) (M₀ m i))
              else 0 := fun t => by
            split_ifs with ht
            · rw [jr_tangent_sum, Finset.sum_eq_single l']
              · rw [jr_tangent_sum, Finset.sum_eq_single inst']
                · rw [jr_tangent_smul_X, show v (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' inst' t) = μ1 k t.val by
                        simp [v, tmplOffDiagVec],
                      baseVal_tmplReg_eq_evalV hwf hθl' inst' t.val t.isLt]
                  ring
                · intro i₁ _ hne
                  rw [jr_tangent_smul_X, show v (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l' i₁ t) = 0 by
                        simp [v, tmplOffDiagVec, hne], map_zero, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro l₁ _ hne
                rw [jr_tangent_sum]
                refine Finset.sum_eq_zero fun i₁ _ => ?_
                rw [jr_tangent_smul_X, show v (ParamIdx.tmpl1 l inst ⟨k, hk⟩ l₁ i₁ t) = 0 by
                      simp [v, tmplOffDiagVec, hne], map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [jr_tangent_zero]
          simp_rw [hsub]
          calc ∑ t : Fin spec.N,
                (if t.val < tg.nPrev ∧ t.val < idx then
                  X ^ (l'.val + inst'.val * repeats m i) * (C (μ1 k t.val) * compXpow (evalV (R := ℝ) spec t.val) (M₀ m i))
                else 0)
              = ∑ t ∈ Finset.univ.filter (fun t : Fin spec.N => t.val < tg.nPrev),
                  (if t.val < idx then
                    X ^ (l'.val + inst'.val * repeats m i) * (C (μ1 k t.val) * compXpow (evalV (R := ℝ) spec t.val) (M₀ m i))
                  else 0) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => by by_cases h1 : t.val < tg.nPrev <;> by_cases h2 : t.val < idx <;> simp [h1, h2]
            _ = ∑ t ∈ Finset.range tg.nPrev,
                  (if t < idx then
                    X ^ (l'.val + inst'.val * repeats m i) * (C (μ1 k t) * compXpow (evalV (R := ℝ) spec t) (M₀ m i))
                  else 0) := by
                refine Finset.sum_nbij (fun t => t.val) ?_ ?_ ?_ ?_
                · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
                · intro t1 _ t2 _ h; exact Fin.ext h
                · intro t ht
                  have ht' := Finset.mem_range.mp ht
                  exact ⟨⟨t, lt_of_lt_of_le ht' (le_trans hnPrev (le_of_lt hidx))⟩,
                    by simp [ht'], rfl⟩
                · intro t _; rfl
            _ = ∑ t ∈ Finset.range tg.nPrev,
                  X ^ (l'.val + inst'.val * repeats m i) *
                    compXpow (if t < idx then C (μ1 k t) * evalV (R := ℝ) spec t else 0) (M₀ m i) := by
                refine Finset.sum_congr rfl fun t _ => by
                  split_ifs with ht
                  · rw [jr_compXpow_mul, jr_compXpow_C]
                  · simp [jr_compXpow_zero]
        rw [hpart2, hpart3, ← mul_add, ← jr_compXpow_add, ← Finset.sum_add_distrib]
        exact congrArg (fun p => X ^ (l'.val + inst'.val * repeats m i) * compXpow p (M₀ m i))
          (Finset.sum_congr rfl fun t _ => by split_ifs <;> ring)
      have htanG : tangent
          ((∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
              if ht : t < idx then
                C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then
                C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b2.getD t 0 : ℕ) : ℝ))) *
                  tmplReg m i spec α β t l inst
              else 0) +
           ∑ t : Fin spec.N,
              if ht : t.val < tg.nPrev ∧ t.val < idx then
                ∑ l₁ : Fin (repeats m i), ∑ i₁ : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l₁ i₁ t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l₁ i₁
              else 0) v =
          X ^ (l'.val + inst'.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then
                C ((tg.b2.getD t 0 : ℕ) : ℝ) * evalG (R := ℝ) spec μ1 μ2 t +
                  C (μ2 k t) * evalV (R := ℝ) spec t
              else 0) (M₀ m i) := by
        rw [tangent_add, tangent_add]
        have hz1 : tangent (∑ t ∈ Finset.range (spec.srcGates[k]).nPrev,
            if ht : t < idx then
              C (MvPolynomial.C (theta α β l.val * (((spec.srcGates[k]).a2.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst
            else 0) v = 0 := by
          rw [jr_tangent_sum]
          refine Finset.sum_eq_zero fun t _ => ?_
          split_ifs <;> simp [hθl, jr_tangent_zero]
        rw [hz1, zero_add]
        have hpart2 : tangent (∑ t ∈ Finset.range tg.nPrev,
            if ht : t < idx then
              C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b2.getD t 0 : ℕ) : ℝ))) *
                tmplReg m i spec α β t l inst
            else 0) v =
          X ^ (l'.val + inst'.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then C ((tg.b2.getD t 0 : ℕ) : ℝ) * evalG (R := ℝ) spec μ1 μ2 t else 0) (M₀ m i) := by
          rw [jr_tangent_sum, jr_compXpow_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          split_ifs with ht
          · rw [show C (MvPolynomial.C ((1 - theta α β l.val) * ((tg.b2.getD t 0 : ℕ) : ℝ))) =
                  (C ((1 - theta α β l.val) * ((tg.b2.getD t 0 : ℕ) : ℝ)) : ℝ[X]).map MvPolynomial.C by simp,
                jr_tangent_fixed_mul, hθl, sub_zero, one_mul, ih t ht (lt_trans ht hidx),
                jr_compXpow_mul, jr_compXpow_C]
            ring
          · simp [jr_tangent_zero, jr_compXpow_zero]
        have hpart3 : tangent (∑ t : Fin spec.N,
            if ht : t.val < tg.nPrev ∧ t.val < idx then
              ∑ l₁ : Fin (repeats m i), ∑ i₁ : Fin (J m i),
                (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l₁ i₁ t) : Param (ParamIdx m i spec)) •
                  tmplReg m i spec α β t.val l₁ i₁
            else 0) v =
          X ^ (l'.val + inst'.val * repeats m i) *
            compXpow (∑ t ∈ Finset.range tg.nPrev,
              if ht : t < idx then C (μ2 k t) * evalV (R := ℝ) spec t else 0) (M₀ m i) := by
          rw [jr_tangent_sum, jr_compXpow_sum, Finset.mul_sum]
          have hsub : ∀ t : Fin spec.N,
              tangent (if ht : t.val < tg.nPrev ∧ t.val < idx then
                ∑ l₁ : Fin (repeats m i), ∑ i₁ : Fin (J m i),
                  (MvPolynomial.X (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l₁ i₁ t) : Param (ParamIdx m i spec)) •
                    tmplReg m i spec α β t.val l₁ i₁
              else 0) v =
              if t.val < tg.nPrev ∧ t.val < idx then
                X ^ (l'.val + inst'.val * repeats m i) * (C (μ2 k t.val) * compXpow (evalV (R := ℝ) spec t.val) (M₀ m i))
              else 0 := fun t => by
            split_ifs with ht
            · rw [jr_tangent_sum, Finset.sum_eq_single l']
              · rw [jr_tangent_sum, Finset.sum_eq_single inst']
                · rw [jr_tangent_smul_X, show v (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' inst' t) = μ2 k t.val by
                        simp [v, tmplOffDiagVec],
                      baseVal_tmplReg_eq_evalV hwf hθl' inst' t.val t.isLt]
                  ring
                · intro i₁ _ hne
                  rw [jr_tangent_smul_X, show v (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l' i₁ t) = 0 by
                        simp [v, tmplOffDiagVec, hne], map_zero, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro l₁ _ hne
                rw [jr_tangent_sum]
                refine Finset.sum_eq_zero fun i₁ _ => ?_
                rw [jr_tangent_smul_X, show v (ParamIdx.tmpl2 l inst ⟨k, hk⟩ l₁ i₁ t) = 0 by
                      simp [v, tmplOffDiagVec, hne], map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [jr_tangent_zero]
          simp_rw [hsub]
          calc ∑ t : Fin spec.N,
                (if t.val < tg.nPrev ∧ t.val < idx then
                  X ^ (l'.val + inst'.val * repeats m i) * (C (μ2 k t.val) * compXpow (evalV (R := ℝ) spec t.val) (M₀ m i))
                else 0)
              = ∑ t ∈ Finset.univ.filter (fun t : Fin spec.N => t.val < tg.nPrev),
                  (if t.val < idx then
                    X ^ (l'.val + inst'.val * repeats m i) * (C (μ2 k t.val) * compXpow (evalV (R := ℝ) spec t.val) (M₀ m i))
                  else 0) := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ => by by_cases h1 : t.val < tg.nPrev <;> by_cases h2 : t.val < idx <;> simp [h1, h2]
            _ = ∑ t ∈ Finset.range tg.nPrev,
                  (if t < idx then
                    X ^ (l'.val + inst'.val * repeats m i) * (C (μ2 k t) * compXpow (evalV (R := ℝ) spec t) (M₀ m i))
                  else 0) := by
                refine Finset.sum_nbij (fun t => t.val) ?_ ?_ ?_ ?_
                · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
                · intro t1 _ t2 _ h; exact Fin.ext h
                · intro t ht
                  have ht' := Finset.mem_range.mp ht
                  exact ⟨⟨t, lt_of_lt_of_le ht' (le_trans hnPrev (le_of_lt hidx))⟩,
                    by simp [ht'], rfl⟩
                · intro t _; rfl
            _ = ∑ t ∈ Finset.range tg.nPrev,
                  X ^ (l'.val + inst'.val * repeats m i) *
                    compXpow (if t < idx then C (μ2 k t) * evalV (R := ℝ) spec t else 0) (M₀ m i) := by
                refine Finset.sum_congr rfl fun t _ => by
                  split_ifs with ht
                  · rw [jr_compXpow_mul, jr_compXpow_C]
                  · simp [jr_compXpow_zero]
        rw [hpart2, hpart3, ← mul_add, ← jr_compXpow_add, ← Finset.sum_add_distrib]
        exact congrArg (fun p => X ^ (l'.val + inst'.val * repeats m i) * compXpow p (M₀ m i))
          (Finset.sum_congr rfl fun t _ => by split_ifs <;> ring)
      rw [htanF, htanG, jr_compXpow_add, jr_compXpow_mul, jr_compXpow_mul]
      ring

/-! ## Section 3: Template Interpolation (`θ_l = 1, θ_{l'} = 0`) & `V`-Basis Spanning -/

/-- For any distinct copies `l ≠ l'`, there exist `(α, β)` with `θ_l = 1` and `θ_{l'} = 0`. -/
lemma exists_theta_pair {M : ℕ} {l l' : Fin M} (hne : l ≠ l') :
    ∃ α β : ℝ, theta α β l.val = 1 ∧ theta α β l'.val = 0 := by
  have hpow_ne : (2 : ℝ) ^ l.val ≠ (2 : ℝ) ^ l'.val := by
    intro h
    have hnat : (2 : ℕ) ^ l.val = (2 : ℕ) ^ l'.val := by exact_mod_cast h
    have hval : l.val = l'.val := Nat.pow_right_injective (by decide : 1 < 2) hnat
    exact hne (Fin.ext hval)
  have hsub : (2 : ℝ) ^ l.val - (2 : ℝ) ^ l'.val ≠ 0 := sub_ne_zero.mpr hpow_ne
  refine ⟨1 / ((2 : ℝ) ^ l.val - (2 : ℝ) ^ l'.val),
          -(2 : ℝ) ^ l'.val / ((2 : ℝ) ^ l.val - (2 : ℝ) ^ l'.val), ?_, ?_⟩
  · unfold theta; field_simp [hsub]; ring
  · unfold theta; field_simp [hsub]; ring

/-- Since `evalV` has non-zero `spec.N × spec.N` determinant (`cert.V_det_ne_zero`),
any real polynomial of degree `< spec.N` is a linear combination of `evalV spec r` (`r < spec.N`)
on its first `spec.N` coefficients. -/
lemma evalV_span_of_cert {i : Fin 8} (cert : TemplateCert i) (y : Fin cert.spec.N → ℝ) :
    ∃ c : Fin cert.spec.N → ℝ, ∀ d : Fin cert.spec.N,
      (∑ r : Fin cert.spec.N, C (c r) * evalV (R := ℝ) cert.spec r.val).coeff d.val = y d := by
  let M : Matrix (Fin cert.spec.N) (Fin cert.spec.N) ℝ :=
    Matrix.of fun r d => (evalV (R := ℝ) cert.spec r.val).coeff d.val
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr cert.V_det_ne_zero
  have hinv : M.transpose * M.transpose⁻¹ = 1 := Matrix.mul_nonsing_inv M.transpose (by rwa [Matrix.det_transpose])
  let c : Fin cert.spec.N → ℝ := M.transpose⁻¹.mulVec y
  refine ⟨c, fun d => ?_⟩
  have hvec : M.transpose.mulVec c = y := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hd := congrFun hvec d
  rw [jr_coeff_sum]
  simp only [coeff_C_mul]
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, mul_comm] using hd

/-- When `θ_l = 1`, `baseVal (tmplReg r l inst)` spans every `compXpow` target on `[0, spec.N)`. -/
lemma baseVal_tmplReg_span_V {m : ℕ} {i : Fin 8} (cert : TemplateCert i)
    (h : Setup m i) {α β : ℝ} {l : Fin (repeats m i)} (hθ : theta α β l.val = 1)
    (inst : Fin (J m i)) (y : Fin cert.spec.N → ℝ) :
    ∃ c : Fin cert.spec.N → ℝ, ∀ d : Fin cert.spec.N,
      (∑ r : Fin cert.spec.N, C (c r) * baseVal (tmplReg m i cert.spec α β r.val l inst)).coeff
        (l.val + inst.val * repeats m i + d.val * M₀ m i) = y d := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  obtain ⟨c, hc⟩ := evalV_span_of_cert cert y
  refine ⟨c, fun d => ?_⟩
  have heq : ∑ r : Fin cert.spec.N, C (c r) * baseVal (tmplReg m i cert.spec α β r.val l inst) =
      X ^ (l.val + inst.val * repeats m i) *
        compXpow (∑ r : Fin cert.spec.N, C (c r) * evalV (R := ℝ) cert.spec r.val) (M₀ m i) := by
    rw [jr_compXpow_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [baseVal_tmplReg_eq_evalV cert.wf hθ inst r.val r.isLt, jr_compXpow_mul, jr_compXpow_C]
    ring
  rw [heq, coeff_compXpow_mul _ hM0_pos]
  have hs : l.val + inst.val * repeats m i ≤ l.val + inst.val * repeats m i + d.val * M₀ m i := Nat.le_add_right _ _
  have hsub : l.val + inst.val * repeats m i + d.val * M₀ m i - (l.val + inst.val * repeats m i) = d.val * M₀ m i :=
    Nat.add_sub_cancel_left _ _
  rw [hsub]
  have hdiv : M₀ m i ∣ d.val * M₀ m i := dvd_mul_left _ _
  rw [ite_eq_left ⟨hs, hdiv⟩, Nat.mul_div_cancel _ hM0_pos]
  exact hc d

/-! ## Section 4A: Direct Gap & Top Block Surjectivity and `evalOut` Bridge -/

/-- Exact tangent of `chainReg 1 c l` along `tmplOffDiagVec` (plus `tmplRead`) at `θ_l = 0, θ_{l'} = 1`,
when `0 < depth m - 6 - tail m` and `c.val < spec.u * J m i`. -/
def tmplReadVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (c : Fin (S m)) (l l' : Fin (repeats m i)) (inst' : Fin (J m i))
    (lam μ1 μ2 : ℕ → ℕ → ℝ) : Point (ParamIdx m i spec)
  | .tmpl1 l₀ i₀ k l₁ i₁ t =>
      if l₀ = l ∧ i₀ = ⟨c.val % J m i, by
            by_cases hJ : 0 < J m i
            · exact Nat.mod_lt _ hJ
            · exact (hJ (Nat.pos_of_ne_zero (by intro h0; have := inst'.isLt; simp [h0] at this))).elim⟩ ∧
          l₁ = l' ∧ i₁ = inst' then μ1 k.val t.val else 0
  | .tmpl2 l₀ i₀ k l₁ i₁ t =>
      if l₀ = l ∧ i₀ = ⟨c.val % J m i, by
            by_cases hJ : 0 < J m i
            · exact Nat.mod_lt _ hJ
            · exact (hJ (Nat.pos_of_ne_zero (by intro h0; have := inst'.isLt; simp [h0] at this))).elim⟩ ∧
          l₁ = l' ∧ i₁ = inst' then μ2 k.val t.val else 0
  | .tmplRead c₀ l₀ l₁ i₁ t =>
      if c₀ = c ∧ l₀ = l ∧ l₁ = l' ∧ i₁ = inst' then lam (c.val / J m i) t.val else 0
  | _ => 0

/-- Setting `ParamIdx.top` directly matches any target polynomial on `[free + rows * H, R]`. -/
def topVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (y : Fin (R m i + 1) → ℝ) :
    Point (ParamIdx m i spec)
  | .top d => y d
  | _ => 0

/-- Setting `ParamIdx.gap` directly matches any target polynomial on every cell gap. -/
def gapVec (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (y : Fin (R m i + 1) → ℝ) :
    Point (ParamIdx m i spec)
  | .gap row l d =>
      let pos := free m i + H m i * row.val + l.val * rowLength m i + rowTotalLoad m i row + d.val
      if h : pos < R m i + 1 then y ⟨pos, h⟩ else 0
  | _ => 0

/-- Adding a `topVec` + `gapVec` perturbation adds the exact target coefficients on all gap
and top positions without affecting any other parameter. -/
lemma topVec_eps (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (y : Fin (R m i + 1) → ℝ) :
    topVec m i spec y .eps = 0 := rfl

lemma gapVec_eps (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (y : Fin (R m i + 1) → ℝ) :
    gapVec m i spec y .eps = 0 := rfl

/-- Exact coefficient formula for the `topPoly` tangent summand evaluated at `topVec`. -/
lemma coeff_top_summand (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (y : Fin (R m i + 1) → ℝ) (hfit : free m i + rows m * H m i ≤ R m i + 1)
    (pos : Fin (R m i + 1)) :
    ((X : ℝ[X]) ^ (free m i + rows m * H m i) *
      ∑ d : Fin (R m i + 1 - (free m i + rows m * H m i)),
        C (topVec m i spec y (ParamIdx.top ⟨free m i + rows m * H m i + d.val, by omega⟩)) *
          (X : ℝ[X]) ^ d.val).coeff pos.val =
      if free m i + rows m * H m i ≤ pos.val then y pos else 0 := by
  rw [Finset.mul_sum, jr_coeff_sum]
  simp_rw [show ∀ (d : Fin (R m i + 1 - (free m i + rows m * H m i))),
      (X : ℝ[X]) ^ (free m i + rows m * H m i) * (C (topVec m i spec y (ParamIdx.top ⟨free m i + rows m * H m i + d.val, by omega⟩)) * X ^ d.val) =
      C (y ⟨free m i + rows m * H m i + d.val, by omega⟩) * X ^ (free m i + rows m * H m i + d.val) from
    fun d => by simp [topVec, pow_add]; ring]
  simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases h : free m i + rows m * H m i ≤ pos.val
  · rw [ite_eq_left h]
    let d0 : Fin (R m i + 1 - (free m i + rows m * H m i)) :=
      ⟨pos.val - (free m i + rows m * H m i), by omega⟩
    rw [Finset.sum_eq_single d0]
    · have heq : pos.val = free m i + rows m * H m i + d0.val := by dsimp [d0]; omega
      rw [ite_eq_left heq, mul_one]
      congr 1; exact Fin.ext heq.symm
    · intro d _ hne
      have : pos.val ≠ free m i + rows m * H m i + d.val := fun heq =>
        hne (Fin.ext (by dsimp [d0]; omega))
      rw [ite_eq_right this, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [ite_eq_right (by omega), mul_zero]

/-- Exact coefficient of `diagBasis` linear combination on a single residue block `[0, w)`. -/
lemma diagBasis_single_coeff {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    (hM : 0 < repeats m i)
    (j : Fin (W m i / repeats m i + 1)) (pos : ℕ) :
    (baseVal (diagBasis m i spec j.val)).coeff pos =
      if pos / repeats m i = j.val then 1 else 0 := by
  rw [coeff_baseVal_diagBasis]
  have hiff : (j.val * repeats m i ≤ pos ∧ pos < (j.val + 1) * repeats m i) ↔ pos / repeats m i = j.val := by
    constructor
    · intro ⟨hlo, hhi⟩
      have h1 : j.val ≤ pos / repeats m i := (Nat.le_div_iff_mul_le hM).mpr hlo
      have h2 : pos / repeats m i < j.val + 1 := (Nat.div_lt_iff_lt_mul hM).mpr hhi
      omega
    · intro heq
      rw [← heq]
      exact ⟨Nat.div_mul_le_self pos (repeats m i),
        by have := Nat.lt_div_mul_add hM (a := pos); ring_nf at this ⊢; omega⟩
  by_cases h : pos / repeats m i = j.val
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hx => h (hiff.mp hx)), ite_eq_right h]

/-- Exact coefficient formula for the `gapPoly` tangent summand evaluated at `gapVec`:
for any valid gap position `(row, l, d)` with `d < rowLength - rowTotalLoad`, it returns `y pos`,
and outside the gap slots it returns `0`. -/
lemma coeff_gap_summand_eq_top_zero (m : ℕ) (i : Fin 8) (spec : TemplateSpec)
    (hH : repeats m i * rowLength m i ≤ H m i)
    (y : Fin (R m i + 1) → ℝ) (pos : Fin (R m i + 1))
    (htop : free m i + rows m * H m i ≤ pos.val) :
    (∑ row : Fin (rows m), ∑ l : Fin (repeats m i),
      (X : ℝ[X]) ^ (free m i + H m i * row.val + l.val * rowLength m i + rowTotalLoad m i row) *
      ∑ d : Fin (rowLength m i - rowTotalLoad m i row),
        C (gapVec m i spec y (ParamIdx.gap row l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) *
          (X : ℝ[X]) ^ d.val).coeff pos.val = 0 := by
  rw [jr_coeff_sum]
  refine Finset.sum_eq_zero fun row _ => ?_
  rw [jr_coeff_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Finset.mul_sum, jr_coeff_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  have hlt : free m i + H m i * row.val + l.val * rowLength m i + rowTotalLoad m i row + d.val <
      free m i + rows m * H m i := by
    have hd : rowTotalLoad m i row + d.val < rowLength m i := by
      have := d.isLt; omega
    have hrl : (l.val + 1) * rowLength m i ≤ repeats m i * rowLength m i :=
      Nat.mul_le_mul_right _ l.isLt
    have hrow : (row.val + 1) * H m i ≤ rows m * H m i := Nat.mul_le_mul_right _ row.isLt
    have hstep1 : H m i * row.val + l.val * rowLength m i + rowTotalLoad m i row + d.val <
        H m i * row.val + (l.val + 1) * rowLength m i := by
      have : (l.val + 1) * rowLength m i = l.val * rowLength m i + rowLength m i := by ring
      omega
    have hstep2 : H m i * row.val + (l.val + 1) * rowLength m i ≤ (row.val + 1) * H m i := by
      have : (row.val + 1) * H m i = H m i * row.val + H m i := by ring
      omega
    omega
  rw [show (X : ℝ[X]) ^ (free m i + H m i * row.val + l.val * rowLength m i + rowTotalLoad m i row) *
        (C (gapVec m i spec y (ParamIdx.gap row l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) * X ^ d.val) =
        C (gapVec m i spec y (ParamIdx.gap row l ⟨d.val, lt_of_lt_of_le d.isLt (Nat.sub_le _ _)⟩)) *
          X ^ (free m i + H m i * row.val + l.val * rowLength m i + rowTotalLoad m i row + d.val) by
        rw [pow_add]; ring,
      coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-! ## Section 4B: Exact `baseVal` of `chainReg` at `θ_l = 1` and `θ_l = 0` -/

private lemma jr_baseVal_zero {σ : Type*} [Fintype σ] :
    baseVal (0 : (Param σ)[X]) = 0 := by simp [baseVal]

private lemma jr_baseVal_sum {σ : Type*} [Fintype σ] {ι : Type*} (s : Finset ι)
    (f : ι → (Param σ)[X]) :
    baseVal (∑ x ∈ s, f x) = ∑ x ∈ s, baseVal (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact jr_baseVal_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, baseVal_add, ih]

private lemma jr_baseVal_X_pow {σ : Type*} [Fintype σ] (e : ℕ) :
    baseVal ((X : (Param σ)[X]) ^ e) = (X : ℝ[X]) ^ e := by
  rw [show ((X : (Param σ)[X]) ^ e) = ((X : ℝ[X]) ^ e).map MvPolynomial.C by simp, baseVal_map_C]

private lemma jr_baseVal_ite_smul_X {σ : Type*} [Fintype σ] (p : Prop) [Decidable p]
    (e : σ) (P : (Param σ)[X]) :
    baseVal (if p then (MvPolynomial.X e : Param σ) • P else 0) = 0 := by
  by_cases h : p
  · rw [ite_eq_left h]; exact baseVal_smul_X_eq_zero e P
  · rw [ite_eq_right h]; exact jr_baseVal_zero

private lemma jr_baseVal_chainReg_step_one {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    {α β : ℝ} {k : ℕ} (hk : k < depth m - 6)
    (c : Fin (S m)) (l : Fin (repeats m i)) (hθ : theta α β l.val = 1) :
    baseVal (chainReg m i spec α β (k + 1) c l) =
      if hlong : k < depth m - 6 - tail m then
        (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i + l.val)
      else
        (X : ℝ[X]) ^ (jumpGamma m i c ⟨k - (depth m - 6 - tail m), by omega⟩) *
          baseVal (chainReg m i spec α β k c l) +
        (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i + l.val) := by
  rw [chainReg, dite_eq_left hk, baseVal_corrected, baseVal_map_C, baseVal_map_C]
  have hflin : ∀ (P : (Param (ParamIdx m i spec))[X]),
      baseVal (P +
        ((if k = 0 then
            ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
              (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
                tmplReg m i spec α β t.val l' inst'
          else
            ∑ reg : Fin (U m i),
              if reg.val < nAt m i (7 + k) then
                (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
                  (if hr : reg.val < n₇ m i then
                    if hM0 : 0 < M₀ m i then
                      tmplReg m i spec α β (reg.val / M₀ m i)
                        ⟨reg.val % repeats m i, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hM0)⟩
                        ⟨(reg.val % M₀ m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                          have := Nat.mod_lt reg.val hM0; unfold M₀ at this; rwa [mul_comm])⟩
                    else 0
                  else
                    if hA0 : 0 < A m i then
                      let q := (reg.val - n₇ m i) / A m i
                      if hq : q < k then
                        let rem := (reg.val - n₇ m i) % A m i
                        chainReg m i spec α β (q + 1)
                          ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                            have := Nat.mod_lt (reg.val - n₇ m i) hA0; unfold A at this; rwa [mul_comm])⟩
                          ⟨rem % repeats m i, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hA0)⟩
                      else 0
                    else 0)
              else 0) +
          (if hshort : depth m - 6 - tail m ≤ k then
            let step := k - (depth m - 6 - tail m)
            if hs : step < tail m + 1 then
              diagPiecePoly m i spec c ⟨step, hs⟩ l
            else 0
          else 0))) = baseVal P := by
    intro P
    rw [baseVal_add, baseVal_add]
    have h1 : baseVal (if k = 0 then
          ∑ l' : Fin (repeats m i), ∑ inst' : Fin (J m i), ∑ t : Fin spec.N,
            (MvPolynomial.X (ParamIdx.tmplRead c l l' inst' t) : Param (ParamIdx m i spec)) •
              tmplReg m i spec α β t.val l' inst'
        else
          ∑ reg : Fin (U m i),
            if reg.val < nAt m i (7 + k) then
              (MvPolynomial.X (ParamIdx.layerF ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
                (if hr : reg.val < n₇ m i then
                  if hM0 : 0 < M₀ m i then
                    tmplReg m i spec α β (reg.val / M₀ m i)
                      ⟨reg.val % repeats m i, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hM0)⟩
                      ⟨(reg.val % M₀ m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                        have := Nat.mod_lt reg.val hM0; unfold M₀ at this; rwa [mul_comm])⟩
                  else 0
                else
                  if hA0 : 0 < A m i then
                    let q := (reg.val - n₇ m i) / A m i
                    if hq : q < k then
                      let rem := (reg.val - n₇ m i) % A m i
                      chainReg m i spec α β (q + 1)
                        ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                          have := Nat.mod_lt (reg.val - n₇ m i) hA0; unfold A at this; rwa [mul_comm])⟩
                        ⟨rem % repeats m i, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hA0)⟩
                    else 0
                  else 0)
            else 0) = 0 := by
      by_cases hk0 : k = 0
      · rw [ite_eq_left hk0, jr_baseVal_sum]; refine Finset.sum_eq_zero fun _ _ => ?_
        rw [jr_baseVal_sum]; refine Finset.sum_eq_zero fun _ _ => ?_
        rw [jr_baseVal_sum]; refine Finset.sum_eq_zero fun _ _ => baseVal_smul_X_eq_zero _ _
      · rw [ite_eq_right hk0, jr_baseVal_sum]
        exact Finset.sum_eq_zero fun _ _ => jr_baseVal_ite_smul_X _ _ _
    have h2 : baseVal (if hshort : depth m - 6 - tail m ≤ k then
          let step := k - (depth m - 6 - tail m)
          if hs : step < tail m + 1 then
            diagPiecePoly m i spec c ⟨step, hs⟩ l
          else 0
        else 0) = 0 := by
      by_cases hshort : depth m - 6 - tail m ≤ k
      · rw [dite_eq_left hshort]
        dsimp only
        by_cases hs : k - (depth m - 6 - tail m) < tail m + 1
        · rw [dite_eq_left hs]
          unfold diagPiecePoly; rw [jr_baseVal_sum]
          exact Finset.sum_eq_zero fun _ _ => jr_baseVal_ite_smul_X _ _ _
        · rw [dite_eq_right hs]; exact jr_baseVal_zero
      · rw [dite_eq_right hshort]; exact jr_baseVal_zero
    rw [h1, h2, add_zero, add_zero]
  have hglin : baseVal
      (∑ reg : Fin (U m i),
        if reg.val < nAt m i (7 + k) then
          (MvPolynomial.X (ParamIdx.layerG ⟨k, hk⟩ c l reg) : Param (ParamIdx m i spec)) •
            (if hr : reg.val < n₇ m i then
              if hM0 : 0 < M₀ m i then
                tmplReg m i spec α β (reg.val / M₀ m i)
                  ⟨reg.val % repeats m i, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hM0)⟩
                  ⟨(reg.val % M₀ m i) / repeats m i, Nat.div_lt_of_lt_mul (by
                    have := Nat.mod_lt reg.val hM0; unfold M₀ at this; rwa [mul_comm])⟩
              else 0
            else
              if hA0 : 0 < A m i then
                let q := (reg.val - n₇ m i) / A m i
                if hq : q < k then
                  let rem := (reg.val - n₇ m i) % A m i
                  chainReg m i spec α β (q + 1)
                    ⟨rem / repeats m i, Nat.div_lt_of_lt_mul (by
                      have := Nat.mod_lt (reg.val - n₇ m i) hA0; unfold A at this; rwa [mul_comm])⟩
                    ⟨rem % repeats m i, Nat.mod_lt _ (Nat.pos_of_mul_pos_left hA0)⟩
                else 0
              else 0)
        else 0) = 0 := by
    rw [jr_baseVal_sum]
    exact Finset.sum_eq_zero fun _ _ => jr_baseVal_ite_smul_X _ _ _
  dsimp only
  by_cases hlong : k < depth m - 6 - tail m
  · rw [ite_eq_left hlong, ite_eq_left hlong, dite_eq_left hlong,
        show layerA m i α β k c l.val = (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) by
          simp [layerA, hlong, hθ],
        show layerD m i α β k c l.val = 0 by simp [layerD, hlong, hθ],
        zero_mul, add_zero, hflin, baseVal_add,
        show C (MvPolynomial.C (theta α β l.val)) = (C (theta α β l.val) : ℝ[X]).map MvPolynomial.C by simp,
        baseVal_mul, baseVal_map_C, hθ, map_one, one_mul, jr_baseVal_X_pow,
        sub_self, map_zero, map_zero, zero_mul, jr_baseVal_zero, add_zero, ← pow_add]
  · have hs : k - (depth m - 6 - tail m) < tail m := by omega
    rw [ite_eq_right hlong, ite_eq_right hlong, dite_eq_right hlong,
        show layerA m i α β k c l.val = (X : ℝ[X]) ^ (jumpGamma m i c ⟨k - (depth m - 6 - tail m), hs⟩) by
          simp [layerA, hlong, hs],
        show layerD m i α β k c l.val = (X : ℝ[X]) ^ (nAt m i (7 + k) + c.val * repeats m i) by
          simp [layerD, hlong, hθ],
        hflin, baseVal_add, jr_baseVal_X_pow, hglin, add_zero]; ring

/-- Below `nAt m i (7 + k + 1)`, at `θ_l = 1`, `baseVal (chainReg (k + 1) c l)` is
the exact single monomial `X ^ (nAt m i (7 + k) + c.val * repeats m i + l.val)`. -/
lemma coeff_baseVal_chainReg_one_lt {m : ℕ} {i : Fin 8} {spec : TemplateSpec}
    {α β : ℝ} {k : ℕ} (hk : k < depth m - 6)
    (c : Fin (S m)) (l : Fin (repeats m i)) (hθ : theta α β l.val = 1)
    (hjump : ∀ (hk_lo : depth m - 6 - tail m ≤ k),
      nAt m i (7 + k + 1) ≤ jumpGamma m i c ⟨k - (depth m - 6 - tail m), by omega⟩)
    {d : ℕ} (hd : d < nAt m i (7 + k + 1)) :
    (baseVal (chainReg m i spec α β (k + 1) c l)).coeff d =
      if d = nAt m i (7 + k) + c.val * repeats m i + l.val then 1 else 0 := by
  rw [jr_baseVal_chainReg_step_one hk c l hθ]
  by_cases hlong : k < depth m - 6 - tail m
  · rw [dite_eq_left hlong, coeff_X_pow]
  · rw [dite_eq_right hlong, coeff_add, coeff_X_pow_mul',
        ite_eq_right (by have := hjump (by omega); omega), zero_add, coeff_X_pow]

/-! ## Section 4C: `allReg` Exact Basis Spanning on `[0, U m i)` at `α = 0, β = 1` -/

lemma theta_zero_one (l : ℕ) : theta (0 : ℝ) 1 l = 1 := by
  unfold theta; ring

/-- At `α = 0, β = 1` (where `θ_l = 1` for all `l`), the `U m i` registers
`baseVal (allReg m i cert.spec 0 1 reg)` span every real vector on `Fin (U m i)`
by a single block-lower-triangular matrix inversion (`cert.V_det_ne_zero` on `[0, n₇)`
and identity diagonal on `[n₇, U)`). -/
lemma allReg_span_at_one {m : ℕ} {i : Fin 8} (cert : TemplateCert i)
    (h : Setup m i) (hN : cert.spec.N = N i)
    (hjump : ∀ (k : ℕ) (hk_lo : depth m - 6 - tail m ≤ k) (hk_hi : k < depth m - 6)
      (c : Fin (S m)),
      nAt m i (7 + k + 1) ≤ jumpGamma m i c ⟨k - (depth m - 6 - tail m), by omega⟩)
    (hnAt_mono : ∀ {a b : ℕ}, 7 ≤ a → a ≤ b → b ≤ depth m + 1 → nAt m i a ≤ nAt m i b)
    (hnAt_step : ∀ (k : ℕ), k < depth m - 6 → nAt m i (7 + k + 1) = nAt m i (7 + k) + A m i)
    (hnAt_base : nAt m i 7 = n₇ m i)
    (hN_pos : 0 < cert.spec.N) (hS_pos : 0 < S m) (hdepth_ge : 6 ≤ depth m)
    (y : Fin (U m i) → ℝ) :
    ∃ c : Fin (U m i) → ℝ, ∀ d : Fin (U m i),
      (∑ reg : Fin (U m i), C (c reg) * baseVal (allReg m i cert.spec 0 1 reg.val)).coeff d.val = y d := by
  have hM0_pos : 0 < M₀ m i := h.room.starting.2.1
  have hM_pos : 0 < repeats m i := by unfold M₀ at hM0_pos; exact Nat.pos_of_mul_pos_left hM0_pos
  have hJ_pos : 0 < J m i := by unfold M₀ at hM0_pos; exact Nat.pos_of_mul_pos_right hM0_pos
  have hA_pos : 0 < A m i := Nat.mul_pos hS_pos hM_pos
  have hn7_eq : n₇ m i = cert.spec.N * M₀ m i := by unfold n₇; rw [hN]
  have hn7_eq' : n₇ m i = M₀ m i * cert.spec.N := by rw [hn7_eq, mul_comm]
  have hn7_le_U : n₇ m i ≤ U m i := by unfold U; exact Nat.le_add_right _ _
  have hli_lt_fn : ∀ (l : Fin (repeats m i)) (inst : Fin (J m i)),
      l.val + inst.val * repeats m i < M₀ m i := fun l inst => by
    have h1 : l.val + inst.val * repeats m i < (inst.val + 1) * repeats m i := by
      rw [Nat.add_mul, one_mul]; have := l.isLt; omega
    have h2 : (inst.val + 1) * repeats m i ≤ J m i * repeats m i :=
      Nat.mul_le_mul_right _ inst.isLt
    exact lt_of_lt_of_le h1 h2
  have hpos_lt_n7 : ∀ (l : Fin (repeats m i)) (inst : Fin (J m i)) (r : Fin cert.spec.N),
      l.val + inst.val * repeats m i + r.val * M₀ m i < n₇ m i := fun l inst r => by
    have hli := hli_lt_fn l inst
    have h1 : l.val + inst.val * repeats m i + r.val * M₀ m i < (r.val + 1) * M₀ m i := by linarith
    have h2 : (r.val + 1) * M₀ m i ≤ cert.spec.N * M₀ m i := Nat.mul_le_mul_right _ r.isLt
    rw [hn7_eq]; exact lt_of_lt_of_le h1 h2

  have hn_eq : ∀ t : ℕ, t ≤ depth m - 6 → nAt m i (7 + t) = n₇ m i + t * A m i := by
    intro t ht
    induction t with
    | zero => simpa using hnAt_base
    | succ t ih =>
      rw [show 7 + (t + 1) = 7 + t + 1 by omega, hnAt_step t (by omega), ih (by omega)]
      ring
  let M : Matrix (Fin (U m i)) (Fin (U m i)) ℝ :=
    Matrix.of fun d reg => (baseVal (allReg m i cert.spec 0 1 reg.val)).coeff d.val
  have hdet_ne : M.det ≠ 0 := by
    have hinj : ∀ c : Fin (U m i) → ℝ, M.mulVec c = 0 → c = 0 := by
      intro c hc
      have hlow : ∀ reg : Fin (U m i), reg.val < n₇ m i → c reg = 0 := by
        intro reg hreg
        let l₀ : Fin (repeats m i) := ⟨reg.val % repeats m i, Nat.mod_lt _ hM_pos⟩
        let inst₀ : Fin (J m i) := ⟨(reg.val % M₀ m i) / repeats m i,
          Nat.div_lt_of_lt_mul (by have := Nat.mod_lt reg.val hM0_pos; unfold M₀ at this; rwa [mul_comm])⟩
        let q₀ : Fin cert.spec.N := ⟨reg.val / M₀ m i, Nat.div_lt_of_lt_mul (by rwa [← hn7_eq'])⟩
        let V : Matrix (Fin cert.spec.N) (Fin cert.spec.N) ℝ :=
          Matrix.of fun d r => (evalV (R := ℝ) cert.spec r.val).coeff d.val
        let cV : Fin cert.spec.N → ℝ := fun r =>
          c ⟨l₀.val + inst₀.val * repeats m i + r.val * M₀ m i,
            lt_of_lt_of_le (hpos_lt_n7 l₀ inst₀ r) hn7_le_U⟩
        have hVzero : V.mulVec cV = 0 := by
          funext d
          have hd_lt_n7 : l₀.val + inst₀.val * repeats m i + d.val * M₀ m i < n₇ m i :=
            hpos_lt_n7 l₀ inst₀ d
          let d_pos : Fin (U m i) := ⟨l₀.val + inst₀.val * repeats m i + d.val * M₀ m i,
            lt_of_lt_of_le hd_lt_n7 hn7_le_U⟩
          have hrow := congrFun hc d_pos
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hrow ⊢
          rw [← hrow]
          have hterm : ∀ x : Fin (U m i),
              (baseVal (allReg m i cert.spec 0 1 x.val)).coeff d_pos.val * c x =
              if hx : x.val < n₇ m i ∧ x.val % repeats m i = l₀.val ∧ (x.val % M₀ m i) / repeats m i = inst₀.val then
                (evalV (R := ℝ) cert.spec (x.val / M₀ m i)).coeff d.val * c x
              else 0 := by
            intro x
            by_cases hx : x.val < n₇ m i
            · unfold allReg
              rw [ite_eq_left hx, dite_eq_left hM0_pos]
              have hr_lt : x.val / M₀ m i < cert.spec.N :=
                Nat.div_lt_of_lt_mul (by rwa [← hn7_eq'])
              rw [baseVal_tmplReg_eq_evalV cert.wf (theta_zero_one _) _ _ hr_lt,
                  coeff_compXpow_mul _ hM0_pos]
              have hx_res : x.val % repeats m i + ((x.val % M₀ m i) / repeats m i) * repeats m i =
                  x.val % M₀ m i := by
                have h1 : x.val % M₀ m i % repeats m i = x.val % repeats m i := by
                  unfold M₀; exact Nat.mod_mod_of_dvd x.val (dvd_mul_left _ _)
                have h2 := Nat.div_add_mod' (x.val % M₀ m i) (repeats m i)
                omega
              have hli_eq := hli_lt_fn l₀ inst₀
              by_cases hres : x.val % repeats m i = l₀.val ∧ (x.val % M₀ m i) / repeats m i = inst₀.val
              · rw [dite_eq_left ⟨hx, hres⟩]
                have hsum_eq : l₀.val + inst₀.val * repeats m i = x.val % M₀ m i := by
                  rw [← hres.1, ← hres.2]; exact hx_res
                have hcond : x.val % M₀ m i ≤ d_pos.val ∧ M₀ m i ∣ (d_pos.val - x.val % M₀ m i) := by
                  dsimp only [d_pos]; rw [hsum_eq]
                  exact ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _⟩
                rw [show x.val % repeats m i + (x.val % M₀ m i) / repeats m i * repeats m i = x.val % M₀ m i from hx_res,
                    ite_eq_left hcond]
                dsimp only [d_pos]; rw [hsum_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hM0_pos]
              · rw [dite_eq_right (fun h => hres h.2)]
                have hne_mod : x.val % M₀ m i ≠ l₀.val + inst₀.val * repeats m i := by
                  intro heq; apply hres
                  have hlt1 : l₀.val < repeats m i := l₀.isLt
                  constructor
                  · have hmod := congrArg (· % repeats m i) heq
                    rw [show x.val % M₀ m i % repeats m i = x.val % repeats m i by
                          unfold M₀; exact Nat.mod_mod_of_dvd x.val (dvd_mul_left _ _),
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1] at hmod
                    exact hmod
                  · have hdiv := congrArg (· / repeats m i) heq
                    rw [Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hlt1, zero_add] at hdiv
                    exact hdiv
                by_cases hcond : x.val % M₀ m i ≤ d_pos.val ∧ M₀ m i ∣ (d_pos.val - x.val % M₀ m i)
                · exfalso
                  obtain ⟨t, ht⟩ := hcond.2
                  have hlt_x : x.val % M₀ m i < M₀ m i := Nat.mod_lt _ hM0_pos
                  have hmod := congrArg (· % M₀ m i) (by
                    have hle : x.val % M₀ m i ≤ d_pos.val := hcond.1
                    dsimp only [d_pos] at ht hle
                    rw [Nat.mul_comm (M₀ m i) t] at ht; omega :
                    l₀.val + inst₀.val * repeats m i + d.val * M₀ m i = x.val % M₀ m i + t * M₀ m i)
                  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                      Nat.mod_eq_of_lt hli_eq, Nat.mod_eq_of_lt hlt_x] at hmod
                  exact hne_mod hmod.symm
                · rw [show x.val % repeats m i + (x.val % M₀ m i) / repeats m i * repeats m i = x.val % M₀ m i from hx_res,
                      ite_eq_right hcond, zero_mul]
            · rw [dite_eq_right (fun h => hx h.1)]
              unfold allReg
              rw [ite_eq_right hx, dite_eq_left hA_pos]
              dsimp only
              set q := (x.val - n₇ m i) / A m i
              have hq_lt : q < depth m - 6 := by
                have hsub : x.val - n₇ m i < (depth m - 6) * A m i := by
                  have := x.isLt; unfold U at this; omega
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have hq_le : 7 + q + 1 ≤ depth m + 1 := by omega
              have hd_lt : d_pos.val < nAt m i (7 + q + 1) :=
                lt_of_lt_of_le hd_lt_n7 (by rw [← hnAt_base]; exact hnAt_mono le_rfl (Nat.le_add_right 7 (q + 1)) hq_le)
              rw [coeff_baseVal_chainReg_one_lt hq_lt _ _ (theta_zero_one _)
                    (fun hk_lo => hjump q hk_lo hq_lt _) hd_lt]
              have hn_ge : n₇ m i ≤ nAt m i (7 + q) := by
                rw [← hnAt_base]; exact hnAt_mono le_rfl (Nat.le_add_right 7 q) (by omega)
              rw [ite_eq_right (by change d_pos.val ≠ _; have : d_pos.val < n₇ m i := hd_lt_n7; omega), zero_mul]
          simp_rw [hterm]
          symm
          calc ∑ x : Fin (U m i),
                (if hx : x.val < n₇ m i ∧ x.val % repeats m i = l₀.val ∧ (x.val % M₀ m i) / repeats m i = inst₀.val then
                  (evalV (R := ℝ) cert.spec (x.val / M₀ m i)).coeff d.val * c x
                else 0)
              = ∑ x ∈ Finset.univ.filter (fun x : Fin (U m i) =>
                  x.val < n₇ m i ∧ x.val % repeats m i = l₀.val ∧ (x.val % M₀ m i) / repeats m i = inst₀.val),
                  (evalV (R := ℝ) cert.spec (x.val / M₀ m i)).coeff d.val * c x := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
            _ = ∑ r : Fin cert.spec.N, V d r * cV r := by
                refine Finset.sum_nbij (fun x => ⟨(x.val % n₇ m i) / M₀ m i,
                  Nat.div_lt_of_lt_mul (by rw [← hn7_eq']; exact Nat.mod_lt _ (by rw [hn7_eq]; exact Nat.mul_pos hN_pos hM0_pos))⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro x₁ hx₁ x₂ hx₂ heq
                  have h1 := (Finset.mem_filter.mp hx₁).2
                  have h2 := (Finset.mem_filter.mp hx₂).2
                  have hq : x₁.val / M₀ m i = x₂.val / M₀ m i := by
                    have := congrArg Fin.val heq
                    dsimp only at this
                    rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at this
                  have hr1 : x₁.val % M₀ m i = l₀.val + inst₀.val * repeats m i := by
                    have hmod : x₁.val % M₀ m i % repeats m i = x₁.val % repeats m i := by
                      unfold M₀; exact Nat.mod_mod_of_dvd x₁.val (dvd_mul_left _ _)
                    have hd1 := Nat.div_add_mod' (x₁.val % M₀ m i) (repeats m i)
                    rw [hmod, h1.2.1, h1.2.2] at hd1; omega
                  have hr2 : x₂.val % M₀ m i = l₀.val + inst₀.val * repeats m i := by
                    have hmod : x₂.val % M₀ m i % repeats m i = x₂.val % repeats m i := by
                      unfold M₀; exact Nat.mod_mod_of_dvd x₂.val (dvd_mul_left _ _)
                    have hd2 := Nat.div_add_mod' (x₂.val % M₀ m i) (repeats m i)
                    rw [hmod, h2.2.1, h2.2.2] at hd2; omega
                  exact Fin.ext (by
                    have d1 := Nat.div_add_mod' x₁.val (M₀ m i)
                    have d2 := Nat.div_add_mod' x₂.val (M₀ m i)
                    rw [hq, hr1] at d1; rw [hr2] at d2; omega)
                · intro r _
                  have hli_eq := hli_lt_fn l₀ inst₀
                  let x : Fin (U m i) := ⟨l₀.val + inst₀.val * repeats m i + r.val * M₀ m i,
                    lt_of_lt_of_le (hpos_lt_n7 l₀ inst₀ r) hn7_le_U⟩
                  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_lt_n7 l₀ inst₀ r, ?_, ?_⟩, ?_⟩
                  · dsimp only [x]
                    rw [show M₀ m i = J m i * repeats m i from rfl,
                        show l₀.val + inst₀.val * repeats m i + r.val * (J m i * repeats m i) =
                            l₀.val + (inst₀.val + r.val * J m i) * repeats m i by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l₀.isLt]
                  · dsimp only [x]
                    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hli_eq,
                        Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt l₀.isLt, zero_add]
                  · apply Fin.ext; dsimp only [x]
                    rw [Nat.mod_eq_of_lt (hpos_lt_n7 l₀ inst₀ r), Nat.add_mul_div_right _ _ hM0_pos, Nat.div_eq_of_lt hli_eq, zero_add]
                · intro x hx
                  have h1 := (Finset.mem_filter.mp hx).2
                  have hr1 : x.val % M₀ m i = l₀.val + inst₀.val * repeats m i := by
                    have hmod : x.val % M₀ m i % repeats m i = x.val % repeats m i := by
                      unfold M₀; exact Nat.mod_mod_of_dvd x.val (dvd_mul_left _ _)
                    have hd1 := Nat.div_add_mod' (x.val % M₀ m i) (repeats m i)
                    rw [hmod, h1.2.1, h1.2.2] at hd1; omega
                  dsimp only [V, cV, Matrix.of_apply]
                  simp only [Nat.mod_eq_of_lt h1.1]
                  congr 1; congr 1; apply Fin.ext
                  have d1 := Nat.div_add_mod' x.val (M₀ m i)
                  change x.val = l₀.val + inst₀.val * repeats m i + x.val / M₀ m i * M₀ m i; rw [hr1] at d1; omega
        have hdetV : IsUnit V.det := isUnit_iff_ne_zero.mpr (by
          change (Matrix.of fun r d : Fin cert.spec.N => (evalV (R := ℝ) cert.spec r.val).coeff d.val).transpose.det ≠ 0
          rw [Matrix.det_transpose]; exact cert.V_det_ne_zero)
        have hcV : cV = 0 := by
          have := congrArg (V⁻¹.mulVec) hVzero
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdetV, Matrix.one_mulVec,
               Matrix.mulVec_zero] at this
        have hreg_eq : l₀.val + inst₀.val * repeats m i + q₀.val * M₀ m i = reg.val := by
          have hmod : reg.val % M₀ m i % repeats m i = reg.val % repeats m i := by
            unfold M₀; exact Nat.mod_mod_of_dvd reg.val (dvd_mul_left _ _)
          have hd1 := Nat.div_add_mod' (reg.val % M₀ m i) (repeats m i)
          have hd2 := Nat.div_add_mod' reg.val (M₀ m i)
          dsimp only [l₀, inst₀, q₀]; omega
        simpa [cV, Fin.ext_iff, hreg_eq] using congrFun hcV q₀
      have hhigh : ∀ (n : ℕ) (reg : Fin (U m i)), reg.val = n → c reg = 0 := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro reg hreg_eq
          by_cases hlt : reg.val < n₇ m i
          · exact hlow reg hlt
          · have hrow := congrFun hc reg
            simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hrow
            rw [Finset.sum_eq_single reg] at hrow
            · unfold allReg at hrow
              rw [ite_eq_right hlt, dite_eq_left hA_pos] at hrow
              dsimp only at hrow
              set q := (reg.val - n₇ m i) / A m i
              set rem := (reg.val - n₇ m i) % A m i
              have hq_lt : q < depth m - 6 := by
                have hsub : reg.val - n₇ m i < (depth m - 6) * A m i := by
                  have := reg.isLt; unfold U at this; omega
                exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have hreg_lt_next : reg.val < nAt m i (7 + q + 1) := by
                rw [add_assoc 7 q 1, hn_eq (q + 1) (by omega), Nat.add_mul, one_mul]
                have hdm := Nat.div_add_mod' (reg.val - n₇ m i) (A m i)
                have hrm := Nat.mod_lt (reg.val - n₇ m i) hA_pos
                dsimp only [q, rem] at hdm hrm ⊢; omega
              have hdecomp : nAt m i (7 + q) + rem / repeats m i * repeats m i + rem % repeats m i = reg.val := by
                rw [hn_eq q (by omega)]
                have h1 := Nat.div_add_mod' rem (repeats m i)
                have h2 := Nat.div_add_mod' (reg.val - n₇ m i) (A m i)
                dsimp only [q, rem] at h1 h2 ⊢; omega
              rw [coeff_baseVal_chainReg_one_lt hq_lt _ _ (theta_zero_one _)
                    (fun hk_lo => hjump q hk_lo hq_lt _) hreg_lt_next,
                  ite_eq_left hdecomp.symm, one_mul] at hrow
              exact hrow
            · intro x _ hne
              by_cases hxl : x.val < n
              · rw [ih x.val hxl x rfl, mul_zero]
              · have hxg : reg.val < x.val := by
                  have : x.val ≠ reg.val := fun heq => hne (Fin.ext heq)
                  omega
                have hxn7 : ¬x.val < n₇ m i := by omega
                unfold allReg
                rw [ite_eq_right hxn7, dite_eq_left hA_pos]
                dsimp only
                set qx := (x.val - n₇ m i) / A m i
                set remx := (x.val - n₇ m i) % A m i
                have hqx_lt : qx < depth m - 6 := by
                  have hsub : x.val - n₇ m i < (depth m - 6) * A m i := by
                    have := x.isLt; unfold U at this; omega
                  exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                set qr := (reg.val - n₇ m i) / A m i
                have hqr_le_qx : qr ≤ qx := Nat.div_le_div_right (by omega)
                have hreg_lt_xnext : reg.val < nAt m i (7 + qx + 1) := by
                  rw [add_assoc 7 qx 1, hn_eq (qx + 1) (by omega), Nat.add_mul, one_mul]
                  have hdm := Nat.div_add_mod' (reg.val - n₇ m i) (A m i)
                  have hrm := Nat.mod_lt (reg.val - n₇ m i) hA_pos
                  have hle : qr * A m i ≤ qx * A m i := Nat.mul_le_mul_right _ hqr_le_qx
                  dsimp only [qr] at hdm hrm hle ⊢; omega
                have hdecompx : nAt m i (7 + qx) + remx / repeats m i * repeats m i + remx % repeats m i = x.val := by
                  rw [hn_eq qx (by omega)]
                  have h1 := Nat.div_add_mod' remx (repeats m i)
                  have h2 := Nat.div_add_mod' (x.val - n₇ m i) (A m i)
                  dsimp only [qx, remx] at h1 h2 ⊢; omega
                rw [coeff_baseVal_chainReg_one_lt hqx_lt _ _ (theta_zero_one _)
                      (fun hk_lo => hjump qx hk_lo hqx_lt _) hreg_lt_xnext,
                    ite_eq_right (by dsimp only [qx, remx] at hdecompx ⊢; omega), zero_mul]
            · intro habs; exact absurd (Finset.mem_univ _) habs
      funext reg; exact hhigh reg.val reg rfl
    intro hdet0
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hc_ne (hinj c hc_zero)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨M⁻¹.mulVec y, fun d => ?_⟩
  rw [jr_coeff_sum]
  simp_rw [coeff_C_mul]
  have hvec : M.mulVec (M⁻¹.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct, M, mul_comm] using congrFun hvec d

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
