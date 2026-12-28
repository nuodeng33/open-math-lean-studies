module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic
public import Ch6Upper.DyadicChart224

/-!
# Soundness of `B224` Polynomial Arithmetic, Polynomial `HasFDerivAt`, and `AnalyticAt`

Connects kernel-evaluated `List B224` polynomial arithmetic directly to `ℝ[X]`, coefficient-wise
`HasFDerivAt` (for both forward and reverse-mode polynomial differentiation), `AnalyticAt ℝ`,
and the hypotheses of `Ch6Upper.BoxInverse.weighted_box_analytic_inverse`.
-/

@[expose] public section
open Polynomial BigOperators
open scoped Matrix

namespace Ch6Upper.Dyadic224

/-! ### 1. Polynomial Coefficient Enclosure `PolyMem` -/

def PolyMem (P : ℝ[X]) (bs : List B224) : Prop :=
  ∀ k : ℕ, (pGet bs k).Mem (P.coeff k)

lemma pGet_nil (k : ℕ) : pGet [] k = bZero := by cases k <;> rfl

lemma pGet_cons_zero (x : B224) (xs : List B224) : pGet (x :: xs) 0 = x := rfl
lemma pGet_cons_succ (x : B224) (xs : List B224) (k : ℕ) : pGet (x :: xs) (k + 1) = pGet xs k := rfl

lemma polyMem_zero : PolyMem (0 : ℝ[X]) [] := by
  intro k; simp [pGet_nil, bZero_mem]

lemma pGet_pPower (n k : ℕ) : pGet (pPower n) k = if k = n then bOne else bZero := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [pPower, pGet]
    | succ k' => simp [pPower, pGet]
  | succ n ih =>
    cases k with
    | zero => simp [pPower, pGet]
    | succ k' => simp [pPower, pGet, ih]

lemma polyMem_power (n : ℕ) : PolyMem ((X : ℝ[X]) ^ n) (pPower n) := by
  intro k
  rw [pGet_pPower, coeff_X_pow]
  by_cases h : k = n
  · subst h; simp [bOne_mem]
  · simp [h, bZero_mem]

lemma pGet_pNeg (a : List B224) (k : ℕ) : pGet (pNeg a) k = bNeg (pGet a k) := by
  induction a generalizing k with
  | nil => simp [pNeg, pGet_nil, bNeg, bZero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

lemma polyMem_neg {P : ℝ[X]} {a : List B224} (h : PolyMem P a) : PolyMem (-P) (pNeg a) := by
  intro k; rw [pGet_pNeg, coeff_neg]; exact bNeg_mem (h k)

lemma pGet_pAdd (a b : List B224) (k : ℕ) : pGet (pAdd a b) k = bAdd (pGet a k) (pGet b k) := by
  induction a generalizing b k with
  | nil =>
    cases b <;> cases k <;> simp [pAdd, pGet_nil, bAdd, bZero]
  | cons x xs ih =>
    cases b with
    | nil => cases k <;> simp [pAdd, pGet_nil, bAdd, bZero]
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => exact ih ys k'

lemma polyMem_add {P Q : ℝ[X]} {a b : List B224} (ha : PolyMem P a) (hb : PolyMem Q b) :
    PolyMem (P + Q) (pAdd a b) := by
  intro k; rw [pGet_pAdd, coeff_add]; exact bAdd_mem (ha k) (hb k)

lemma polyMem_sub {P Q : ℝ[X]} {a b : List B224} (ha : PolyMem P a) (hb : PolyMem Q b) :
    PolyMem (P - Q) (pSub a b) := by
  rw [sub_eq_add_neg]; exact polyMem_add ha (polyMem_neg hb)

lemma pGet_map_bMul (s : B224) (a : List B224) (k : ℕ) :
    pGet (a.map (bMul s)) k = bMul s (pGet a k) := by
  induction a generalizing k with
  | nil =>
    simp [pGet_nil, bMul, bIsZero, bZero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

lemma polyMem_scale {c : ℝ} {s : B224} {P : ℝ[X]} {a : List B224}
    (hs : s.Mem c) (ha : PolyMem P a) :
    PolyMem (C c * P) (pScale s a) := by
  intro k
  rw [coeff_C_mul]
  unfold pScale
  by_cases hz : bIsZero s = true
  · rw [hz]; dsimp [cond]
    simp only [bIsZero, Bool.and_eq_true, beq_iff_eq] at hz
    have hc0 : c = 0 := by
      unfold B224.Mem at hs; rw [hz.1, hz.2] at hs; simp at hs; exact hs
    rw [hc0, zero_mul, pGet_nil]; exact bZero_mem
  · simp only [Bool.not_eq_true] at hz; rw [hz]; dsimp [cond]
    by_cases ho : bIsOne s = true
    · rw [ho]; dsimp [cond]
      simp only [bIsOne, Bool.and_eq_true, beq_iff_eq] at ho
      have hc1 : c = 1 := by
        unfold B224.Mem at hs
        rw [ho.1, ho.2, U224_cast, div_self (ne_of_gt U224R_pos)] at hs
        simp [sub_eq_zero] at hs; exact hs
      rw [hc1, one_mul]; exact ha k
    · simp only [Bool.not_eq_true] at ho; rw [ho]; dsimp [cond]
      rw [pGet_map_bMul]
      exact bMul_mem hs (ha k)

lemma pGet_map_bScaleInt (m : Int) (a : List B224) (k : ℕ) :
    pGet (a.map (bScaleInt m)) k = bScaleInt m (pGet a k) := by
  induction a generalizing k with
  | nil => simp [pGet_nil, bScaleInt, bZero]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

lemma polyMem_scaleInt (m : Int) {P : ℝ[X]} {a : List B224} (ha : PolyMem P a) :
    PolyMem (C (m : ℝ) * P) (pScaleInt m a) := by
  intro k
  rw [coeff_C_mul]
  unfold pScaleInt
  by_cases h0 : (m == 0) = true
  · rw [h0]; dsimp [cond]
    have hm : m = 0 := by simpa using h0
    subst hm; simp [pGet_nil, bZero_mem]
  · simp only [Bool.not_eq_true] at h0; rw [h0]; dsimp [cond]
    by_cases h1 : (m == 1) = true
    · rw [h1]; dsimp [cond]
      have hm : m = 1 := by simpa using h1
      subst hm; simp [ha k]
    · simp only [Bool.not_eq_true] at h1; rw [h1]; dsimp [cond]
      rw [pGet_map_bScaleInt]
      exact bScaleInt_mem m (ha k)

lemma polyMem_shiftX {P : ℝ[X]} {a : List B224} (ha : PolyMem P a) :
    PolyMem (X * P) (bZero :: a) := by
  intro k
  cases k with
  | zero => simp [pGet, bZero_mem]
  | succ k' => simpa [pGet, coeff_X_mul] using ha k'

lemma polyMem_mul_aux : ∀ (a : List B224) (P Q : ℝ[X]) (b : List B224),
    PolyMem P a → PolyMem Q b → PolyMem (P * Q) (pMul a b)
  | [], P, Q, b, ha, _ => by
    have hP : P = 0 := by
      ext k
      have hk := ha k
      rw [pGet_nil] at hk
      unfold B224.Mem bZero at hk; simp at hk; exact hk
    rw [hP, zero_mul]; exact polyMem_zero
  | [x], P, Q, b, ha, hb => by
    have hP : P = C (P.coeff 0) := by
      ext k
      cases k with
      | zero => simp
      | succ k' =>
        have hk := ha (k' + 1)
        simp only [pGet_cons_succ, pGet_nil, B224.Mem, bZero] at hk
        simp at hk
        simp [hk]
    rw [hP]
    exact polyMem_scale (ha 0) hb
  | x :: y :: xs, P, Q, b, ha, hb => by
    let P1 : ℝ[X] := Polynomial.divX P
    have hP_eq : P = C (P.coeff 0) + X * P1 := by
      ext k
      cases k with
      | zero => simp
      | succ k' => simp [P1, coeff_divX]
    have hP1_mem : PolyMem P1 (y :: xs) := by
      intro k
      simpa [P1, coeff_divX, pGet_cons_succ] using ha (k + 1)
    have hPQ : P * Q = C (P.coeff 0) * Q + X * (P1 * Q) := by
      conv_lhs => rw [hP_eq]
      ring
    rw [hPQ]
    change PolyMem (C (P.coeff 0) * Q + X * (P1 * Q))
      (pAdd (pScale x b) (bZero :: pMul (y :: xs) b))
    exact polyMem_add (polyMem_scale (ha 0) hb)
      (polyMem_shiftX (polyMem_mul_aux (y :: xs) P1 Q b hP1_mem hb))

lemma polyMem_mul {P Q : ℝ[X]} {a b : List B224} (ha : PolyMem P a) (hb : PolyMem Q b) :
    PolyMem (P * Q) (pMul a b) :=
  polyMem_mul_aux a P Q b ha hb

/-! ### 2. Coefficient-wise `PolyAnalyticAt` and `PolyDiffAt` -/

abbrev VecN (n : ℕ) := Ch6Upper.BoxInverse.VecN n

def PolyAnalyticAt (n : ℕ) (P : VecN n → ℝ[X]) (z : VecN n) : Prop :=
  ∀ k : ℕ, AnalyticAt ℝ (fun w => (P w).coeff k) z

lemma polyAnalyticAt_const {n : ℕ} (P₀ : ℝ[X]) (z : VecN n) :
    PolyAnalyticAt n (fun _ => P₀) z :=
  fun _ => analyticAt_const

lemma polyAnalyticAt_coord {n : ℕ} (i : Fin n) (z : VecN n) :
    PolyAnalyticAt n (fun w => C (w i)) z := by
  intro k
  cases k with
  | zero =>
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt z
    convert h using 1
    ext w; simp [coeff_C]
  | succ k' =>
    simpa [coeff_C] using (analyticAt_const (v := (0 : ℝ)) (x := z))

lemma polyAnalyticAt_add {n : ℕ} {P Q : VecN n → ℝ[X]} {z : VecN n}
    (hP : PolyAnalyticAt n P z) (hQ : PolyAnalyticAt n Q z) :
    PolyAnalyticAt n (fun w => P w + Q w) z := by
  intro k
  convert (hP k).add (hQ k) using 1
  ext w; simp

lemma polyAnalyticAt_sub {n : ℕ} {P Q : VecN n → ℝ[X]} {z : VecN n}
    (hP : PolyAnalyticAt n P z) (hQ : PolyAnalyticAt n Q z) :
    PolyAnalyticAt n (fun w => P w - Q w) z := by
  intro k
  convert (hP k).sub (hQ k) using 1
  ext w; simp

lemma polyAnalyticAt_neg {n : ℕ} {P : VecN n → ℝ[X]} {z : VecN n}
    (hP : PolyAnalyticAt n P z) :
    PolyAnalyticAt n (fun w => -P w) z := by
  intro k
  convert (hP k).neg using 1
  ext w; simp

lemma polyAnalyticAt_mul {n : ℕ} {P Q : VecN n → ℝ[X]} {z : VecN n}
    (hP : PolyAnalyticAt n P z) (hQ : PolyAnalyticAt n Q z) :
    PolyAnalyticAt n (fun w => P w * Q w) z := by
  intro k
  have hfn : (fun w => (P w * Q w).coeff k) =
      fun w => ∑ ij ∈ Finset.antidiagonal k, (P w).coeff ij.1 * (Q w).coeff ij.2 := by
    ext w; exact coeff_mul (P w) (Q w) k
  rw [hfn]
  exact Finset.analyticAt_fun_sum _ fun ij _ => (hP ij.1).mul (hQ ij.2)

/-- Coefficient-wise Fréchet derivative of a polynomial-valued map `P : VecN n → ℝ[X]`. -/
def PolyDiffAt (n : ℕ) (P : VecN n → ℝ[X]) (z : VecN n) (dP : Fin n → ℝ[X]) : Prop :=
  ∀ k : ℕ, HasFDerivAt (fun w => (P w).coeff k)
    (∑ j : Fin n, ((dP j).coeff k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) z

lemma polyDiffAt_const {n : ℕ} (P₀ : ℝ[X]) (z : VecN n) :
    PolyDiffAt n (fun _ => P₀) z (fun _ => 0) := by
  intro k
  simpa using hasFDerivAt_const (P₀.coeff k) z

lemma polyDiffAt_coord {n : ℕ} (i : Fin n) (z : VecN n) :
    PolyDiffAt n (fun w => C (w i)) z (fun j => if j = i then (1 : ℝ[X]) else 0) := by
  intro k
  cases k with
  | zero =>
    have hsum : (∑ j : Fin n, ((if j = i then (1 : ℝ[X]) else 0).coeff 0) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt (x := z)
    convert h using 1
    ext w; simp [coeff_C]
  | succ k' =>
    have hsum : (∑ j : Fin n, ((if j = i then (1 : ℝ[X]) else 0).coeff (k' + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : j = i <;> simp [h, coeff_one]
    rw [hsum]
    simpa [coeff_C] using hasFDerivAt_const (0 : ℝ) z

lemma polyDiffAt_add {n : ℕ} {P Q : VecN n → ℝ[X]} {z : VecN n} {dP dQ : Fin n → ℝ[X]}
    (hP : PolyDiffAt n P z dP) (hQ : PolyDiffAt n Q z dQ) :
    PolyDiffAt n (fun w => P w + Q w) z (fun j => dP j + dQ j) := by
  intro k
  have hsum : (∑ j : Fin n, ((dP j + dQ j).coeff k) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
      (∑ j : Fin n, ((dP j).coeff k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) +
      (∑ j : Fin n, ((dQ j).coeff k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_add, add_smul]
  rw [hsum]
  simpa [coeff_add] using (hP k).fun_add (hQ k)

lemma polyDiffAt_neg {n : ℕ} {P : VecN n → ℝ[X]} {z : VecN n} {dP : Fin n → ℝ[X]}
    (hP : PolyDiffAt n P z dP) :
    PolyDiffAt n (fun w => -P w) z (fun j => -dP j) := by
  intro k
  have hsum : (∑ j : Fin n, ((-dP j).coeff k) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) =
      -(∑ j : Fin n, ((dP j).coeff k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_neg]
    exact neg_smul ((dP j).coeff k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
  rw [hsum]
  simpa [coeff_neg] using (hP k).fun_neg

lemma polyDiffAt_sub {n : ℕ} {P Q : VecN n → ℝ[X]} {z : VecN n} {dP dQ : Fin n → ℝ[X]}
    (hP : PolyDiffAt n P z dP) (hQ : PolyDiffAt n Q z dQ) :
    PolyDiffAt n (fun w => P w - Q w) z (fun j => dP j - dQ j) := by
  simpa [sub_eq_add_neg] using polyDiffAt_add hP (polyDiffAt_neg hQ)

lemma polyDiffAt_mul {n : ℕ} {P Q : VecN n → ℝ[X]} {z : VecN n} {dP dQ : Fin n → ℝ[X]}
    (hP : PolyDiffAt n P z dP) (hQ : PolyDiffAt n Q z dQ) :
    PolyDiffAt n (fun w => P w * Q w) z (fun j => dP j * Q z + P z * dQ j) := by
  intro k
  have hfn : (fun w => (P w * Q w).coeff k) =
      fun w => ∑ ij ∈ Finset.antidiagonal k, (P w).coeff ij.1 * (Q w).coeff ij.2 := by
    ext w; exact coeff_mul (P w) (Q w) k
  rw [hfn]
  have hder := HasFDerivAt.fun_sum (u := Finset.antidiagonal k)
    (fun ij _ => (hP ij.1).fun_mul (hQ ij.2))
  convert hder using 1
  ext v
  simp
  have hR : (∑ i ∈ Finset.antidiagonal k,
      ((P z).coeff i.1 * ∑ j : Fin n, (dQ j).coeff i.2 * v j +
        (Q z).coeff i.2 * ∑ j : Fin n, (dP j).coeff i.1 * v j)) =
      ∑ j : Fin n, ((∑ i ∈ Finset.antidiagonal k,
        ((dP j).coeff i.1 * (Q z).coeff i.2 + (P z).coeff i.1 * (dQ j).coeff i.2)) * v j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ => ?_
    ring
  rw [hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul, coeff_mul, ← Finset.sum_add_distrib]

/-- Extracting the exact directional derivative `(fderiv ℝ Φ z (Pi.single k 1)) i` from `PolyDiffAt`. -/
lemma fderiv_single_of_polyDiffAt {n : ℕ} {P : VecN n → ℝ[X]} {z : VecN n} {dP : Fin n → ℝ[X]}
    (hP : PolyDiffAt n P z dP) (idx : Fin n → ℕ) (cStar : VecN n) :
    let Φ : VecN n → VecN n := fun w i => (P w).coeff (idx i) - cStar i
    ∀ (k i : Fin n), ((fderiv ℝ Φ z) (Pi.single k 1)) i = (dP k).coeff (idx i) := by
  intro Φ k i
  let L : VecN n →L[ℝ] VecN n :=
    ContinuousLinearMap.pi fun r : Fin n =>
      ∑ j : Fin n, ((dP j).coeff (idx r)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hΦ : HasFDerivAt Φ L z := by
    rw [hasFDerivAt_pi]
    intro r
    simpa [Φ, L] using (hP (idx r)).fun_sub (hasFDerivAt_const (cStar r) z)
  rw [hΦ.fderiv]
  simp [L, Pi.single_apply]

end Ch6Upper.Dyadic224
