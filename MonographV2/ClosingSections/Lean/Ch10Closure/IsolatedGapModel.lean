import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Ch10Closure.GenericFiniteFibers

/-!
# Chapter 10, §10.11 (pp. 281–286): Isolated Gap in the Comparison Model

Complete Lean 4 formalization of the real normalized parameter space for the comparison model
(F1)–(F7), `k = 3, 4, 5`, `n = 12k - 4 ∈ {32, 44, 56}`, both signs `a ∈ {1, 2}`:
- Exact (F1)–(F2) definitions polymorphic over any `[CommRing R]`.
- Exact (F3) leading coefficient relations.
- Exact (F7) second-drop identities and strict negativity `z' = -z^2 - a < 0` and
  `2z' - z = -2z^2 - z - 2a < 0` for `a = 1, 2`.
- Exact shift gauge invariance `Q ↦ Q + C c`, `w' ↦ w' - C c * D` and normal-form covering
  at `32 → 44` (`41` vs `42`), `44 → 56` (`54` vs `54`), and two-step prescribed history
  `32 → 44 → 56` (`53` vs `54`, applying the constant-shift gauge at BOTH stages).
- Unconditional thin-image theorems (`interior (closure (Set.range ...)) = ∅`) for
  `32 → 44` (`41 < 42`) and `32 → 44 → 56` (`53 < 54`).

All theorems concern strictly the §10.11 comparison model (never general MF-25 density).
-/

namespace Ch10Closure.IsolatedGapModel

open Polynomial
open Ch10Closure.GenericFiniteFibers

section PolymorphicModel

variable {R : Type*} [CommRing R]

/-- (F1) `u = k*z + (k - 1)*(z^2 + a)`. -/
def uVal (k : ℕ) (a z : R) : R :=
  (k : R) * z + ((k - 1 : ℕ) : R) * (z ^ 2 + a)

/-- (F1) `d = -(k + 1)*z - k*(z^2 + a)`. -/
def dVal (k : ℕ) (a z : R) : R :=
  -((k + 1 : ℕ) : R) * z - (k : R) * (z ^ 2 + a)

/-- (F1) `w = u + (g - z - (k - 1)*d) * invK` where `invK = 1 / k`. -/
def wVal (k : ℕ) (invK a z g : R) : R :=
  uVal k a z + (g - z - ((k - 1 : ℕ) : R) * dVal k a z) * invK

/-- (F1) `H = X^8 + u*X^6 + X^5 + w*X^3`. -/
noncomputable def HPoly (k : ℕ) (invK a z g : R) : Polynomial R :=
  X ^ 8 + C (uVal k a z) * X ^ 6 + X ^ 5 + C (wVal k invK a z g) * X ^ 3

/-- (F1) `L = X^4 + d*X^2 - X`. -/
noncomputable def LPoly (k : ℕ) (a z : R) : Polynomial R :=
  X ^ 4 + C (dVal k a z) * X ^ 2 - X

/-- (F1) `T = H * L`. -/
noncomputable def TPoly (k : ℕ) (invK a z g : R) : Polynomial R :=
  HPoly k invK a z g * LPoly k a z

/-- (F2) Basis of `B_3 = E + ⟨H, T, T*H⟩` (`dim = 7`). -/
noncomputable def basisB3 (inv3 a z g : R) : Fin 7 → Polynomial R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X
  | ⟨2, _⟩ => X ^ 2
  | ⟨3, _⟩ => X ^ 4
  | ⟨4, _⟩ => HPoly 3 inv3 a z g
  | ⟨5, _⟩ => TPoly 3 inv3 a z g
  | ⟨6, _⟩ => TPoly 3 inv3 a z g * HPoly 3 inv3 a z g

/-- (F2) Basis of `B_4 = E + ⟨H, T, T*H, T^2⟩` (`dim = 8`). -/
noncomputable def basisB4 (inv4 a z g : R) : Fin 8 → Polynomial R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X
  | ⟨2, _⟩ => X ^ 2
  | ⟨3, _⟩ => X ^ 4
  | ⟨4, _⟩ => HPoly 4 inv4 a z g
  | ⟨5, _⟩ => TPoly 4 inv4 a z g
  | ⟨6, _⟩ => TPoly 4 inv4 a z g * HPoly 4 inv4 a z g
  | ⟨7, _⟩ => TPoly 4 inv4 a z g ^ 2

/-- (F2) Basis of `B_5 = E + ⟨H, T, T*H, T^2, T^3*H⟩` (`dim = 9`). -/
noncomputable def basisB5 (inv5 a z g : R) : Fin 9 → Polynomial R
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X
  | ⟨2, _⟩ => X ^ 2
  | ⟨3, _⟩ => X ^ 4
  | ⟨4, _⟩ => HPoly 5 inv5 a z g
  | ⟨5, _⟩ => TPoly 5 inv5 a z g
  | ⟨6, _⟩ => TPoly 5 inv5 a z g * HPoly 5 inv5 a z g
  | ⟨7, _⟩ => TPoly 5 inv5 a z g ^ 2
  | ⟨8, _⟩ => TPoly 5 inv5 a z g ^ 3 * HPoly 5 inv5 a z g

/-- (F6) Divisor `D ∈ T + ⟨H, E⟩` with 5 lower parameters `dParams : Fin 5 → R`. -/
noncomputable def DPoly (k : ℕ) (invK a z g : R) (dParams : Fin 5 → R) : Polynomial R :=
  TPoly k invK a z g
    + C (dParams 0)
    + C (dParams 1) * X
    + C (dParams 2) * X ^ 2
    + C (dParams 3) * X ^ 4
    + C (dParams 4) * HPoly k invK a z g

/-- Linear combination of `basisB3`. -/
noncomputable def linCombB3 (inv3 a z g : R) (c : Fin 7 → R) : Polynomial R :=
  ∑ i : Fin 7, C (c i) * basisB3 inv3 a z g i

/-- Linear combination of `basisB4`. -/
noncomputable def linCombB4 (inv4 a z g : R) (c : Fin 8 → R) : Polynomial R :=
  ∑ i : Fin 8, C (c i) * basisB4 inv4 a z g i

/-- Exact shift gauge invariance: `(Q + C c) * D + (w' - C c * D) = Q * D + w'`. -/
theorem shift_gauge_invariant (Q D w' : Polynomial R) (c : R) :
    (Q + C c) * D + (w' - C c * D) = Q * D + w' := by
  ring

/-- `DPoly` for `k = 3` is an explicit `B_3`-linear combination. -/
lemma DPoly_eq_linCombB3 (inv3 a z g : R) (dParams : Fin 5 → R) :
    DPoly 3 inv3 a z g dParams =
      linCombB3 inv3 a z g ![dParams 0, dParams 1, dParams 2, dParams 3, dParams 4, 1, 0] := by
  simp only [DPoly, linCombB3, Fin.sum_univ_seven, basisB3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, map_one, map_zero, one_mul, zero_mul, mul_one, add_zero]
  ring

/-- `DPoly` for `k = 4` is an explicit `B_4`-linear combination. -/
lemma DPoly_eq_linCombB4 (inv4 a z g : R) (dParams : Fin 5 → R) :
    DPoly 4 inv4 a z g dParams =
      linCombB4 inv4 a z g ![dParams 0, dParams 1, dParams 2, dParams 3, dParams 4, 1, 0, 0] := by
  simp only [DPoly, linCombB4, Fin.sum_univ_eight, basisB4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, map_one, map_zero, one_mul, zero_mul, mul_one, add_zero]
  ring

/-- Normalized degree-`n` quotient polynomial `Q` (monic, centered, third drop 1)
parameterized by `z`, constant `q0`, and lower coefficients `qLow : Fin (n - 4) → R`
for degrees `1, ..., n - 4`. -/
noncomputable def QPolyFull (n : ℕ) (z q0 : R) (qLow : Fin (n - 4) → R) : Polynomial R :=
  X ^ n + C z * X ^ (n - 2) + X ^ (n - 3) + C q0 +
    ∑ j : Fin (n - 4), C (qLow j) * X ^ (j.val + 1)

/-- Extract the `n - 2` normalized coordinates of a monic centered third-drop-1 polynomial
of degree `n`: index `0` is `coeff (n - 2)` (second drop), indices `1..n-3` are `coeff 0..coeff (n-4)`. -/
noncomputable def extractTarget (n : ℕ) (P : Polynomial R) : Fin (n - 2) → R :=
  fun i => if i.val = 0 then P.coeff (n - 2) else P.coeff (i.val - 1)

/-- Normalized 41-parameter `32 → 44` extension polynomial (`q0 = 0` by shift gauge). -/
noncomputable def ext32to44PolyOf (inv3 a : R) (p : Fin 41 → R) : Polynomial R :=
  let z := p 0
  let g := p 27
  let qLow : Fin 28 → R := fun j => p ⟨j.val + 1, by omega⟩
  let dParams : Fin 5 → R := fun j => p ⟨j.val + 29, by omega⟩
  let wParams : Fin 7 → R := fun j => p ⟨j.val + 34, by omega⟩
  QPolyFull 32 z 0 qLow * DPoly 3 inv3 a z g dParams + linCombB3 inv3 a z g wParams

/-- Normalized 54-parameter `44 → 56` extension polynomial (`q0 = 0` by shift gauge). -/
noncomputable def ext44to56PolyOf (inv4 a : R) (p : Fin 54 → R) : Polynomial R :=
  let z := p 0
  let g := p 39
  let qLow : Fin 40 → R := fun j => p ⟨j.val + 1, by omega⟩
  let dParams : Fin 5 → R := fun j => p ⟨j.val + 41, by omega⟩
  let wParams : Fin 8 → R := fun j => p ⟨j.val + 46, by omega⟩
  QPolyFull 44 z 0 qLow * DPoly 4 inv4 a z g dParams + linCombB4 inv4 a z g wParams

/-- Normalized 53-parameter two-step prescribed-history `32 → 44 → 56` extension polynomial
(`q1_0 = 0` and `w1_0 = 0` by the constant-shift gauge at BOTH stages). -/
noncomputable def ext32to44to56PolyOf (inv3 a : R) (p : Fin 53 → R) : Polynomial R :=
  let z := p 0
  let g := p 27
  let qLow : Fin 28 → R := fun j => p ⟨j.val + 1, by omega⟩
  let d1Params : Fin 5 → R := fun j => p ⟨j.val + 29, by omega⟩
  let w1Params : Fin 7 → R := fun j =>
    if h : j.val = 0 then 0 else p ⟨j.val + 33, by omega⟩
  let Q1 := QPolyFull 32 z 0 qLow
  let D1 := DPoly 3 inv3 a z g d1Params
  let w1 := linCombB3 inv3 a z g w1Params
  let Q2 := Q1 * D1 + w1
  let d2Params : Fin 5 → R := fun j => p ⟨j.val + 40, by omega⟩
  let D2 := DPoly 3 inv3 a z g d2Params
  let w2B3 : Fin 7 → R := fun j => p ⟨j.val + 45, by omega⟩
  let w2Q1 : R := p 52
  let w2 := linCombB3 inv3 a z g w2B3 + C w2Q1 * Q1
  Q2 * D2 + w2

/-- Helper: `RingHom` commutes with `Polynomial.map` on `uVal`, `dVal`, `wVal`, `HPoly`, `LPoly`, `TPoly`. -/
lemma map_HPoly {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (invK a z g : R) :
    (HPoly k invK a z g).map φ = HPoly k (φ invK) (φ a) (φ z) (φ g) := by
  simp [HPoly, uVal, dVal, wVal, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, map_add, map_sub, map_mul, map_neg, map_pow, map_natCast]

lemma map_LPoly {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (a z : R) :
    (LPoly k a z).map φ = LPoly k (φ a) (φ z) := by
  simp [LPoly, dVal, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, map_add, map_sub, map_mul, map_neg, map_pow, map_natCast]

lemma map_TPoly {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (invK a z g : R) :
    (TPoly k invK a z g).map φ = TPoly k (φ invK) (φ a) (φ z) (φ g) := by
  simp [TPoly, Polynomial.map_mul, map_HPoly, map_LPoly]

lemma map_DPoly {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (invK a z g : R)
    (dParams : Fin 5 → R) :
    (DPoly k invK a z g dParams).map φ = DPoly k (φ invK) (φ a) (φ z) (φ g) (fun i => φ (dParams i)) := by
  simp [DPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, map_TPoly, map_HPoly]

lemma map_linCombB3 {S : Type*} [CommRing S] (φ : R →+* S) (inv3 a z g : R) (c : Fin 7 → R) :
    (linCombB3 inv3 a z g c).map φ = linCombB3 (φ inv3) (φ a) (φ z) (φ g) (fun i => φ (c i)) := by
  simp only [linCombB3, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [basisB3, map_HPoly, map_TPoly, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]

lemma map_linCombB4 {S : Type*} [CommRing S] (φ : R →+* S) (inv4 a z g : R) (c : Fin 8 → R) :
    (linCombB4 inv4 a z g c).map φ = linCombB4 (φ inv4) (φ a) (φ z) (φ g) (fun i => φ (c i)) := by
  simp only [linCombB4, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [basisB4, map_HPoly, map_TPoly, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]

lemma map_QPolyFull {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (z q0 : R)
    (qLow : Fin (n - 4) → R) :
    (QPolyFull n z q0 qLow).map φ = QPolyFull n (φ z) (φ q0) (fun j => φ (qLow j)) := by
  simp [QPolyFull, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]

lemma map_ext32to44PolyOf {S : Type*} [CommRing S] (φ : R →+* S) (inv3 a : R) (p : Fin 41 → R) :
    (ext32to44PolyOf inv3 a p).map φ = ext32to44PolyOf (φ inv3) (φ a) (fun i => φ (p i)) := by
  simp [ext32to44PolyOf, Polynomial.map_add, Polynomial.map_mul, map_QPolyFull, map_DPoly,
    map_linCombB3, map_zero]

lemma map_ext44to56PolyOf {S : Type*} [CommRing S] (φ : R →+* S) (inv4 a : R) (p : Fin 54 → R) :
    (ext44to56PolyOf inv4 a p).map φ = ext44to56PolyOf (φ inv4) (φ a) (fun i => φ (p i)) := by
  simp [ext44to56PolyOf, Polynomial.map_add, Polynomial.map_mul, map_QPolyFull, map_DPoly,
    map_linCombB4, map_zero]

lemma map_ext32to44to56PolyOf {S : Type*} [CommRing S] (φ : R →+* S) (inv3 a : R) (p : Fin 53 → R) :
    (ext32to44to56PolyOf inv3 a p).map φ = ext32to44to56PolyOf (φ inv3) (φ a) (fun i => φ (p i)) := by
  dsimp only [ext32to44to56PolyOf]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_mul, map_QPolyFull, map_DPoly, map_DPoly,
    map_linCombB3, map_linCombB3, Polynomial.map_C, map_zero]
  have hw1 : (fun i : Fin 7 => φ (if h : i.val = 0 then 0 else p ⟨i.val + 33, by omega⟩)) =
      (fun i : Fin 7 => if h : i.val = 0 then 0 else φ (p ⟨i.val + 33, by omega⟩)) := by
    funext i; by_cases hi : i.val = 0 <;> simp [hi]
  rw [hw1]

lemma extractTarget_map {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (P : Polynomial R)
    (i : Fin (n - 2)) :
    extractTarget n (P.map φ) i = φ (extractTarget n P i) := by
  simp only [extractTarget]
  split_ifs <;> simp [Polynomial.coeff_map]

end PolymorphicModel

section RealIdentitiesAndGauge

/-- (F3) First leading relation: `k*u + (k - 1)*d = z` for all `k ≥ 1`. -/
theorem f3_relation_1 (k : ℕ) (hk : 1 ≤ k) (a z : ℝ) :
    (k : ℝ) * uVal k a z + ((k - 1 : ℕ) : ℝ) * dVal k a z = z := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
  have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  simp only [uVal, dVal, hk1, hk2]
  ring

/-- (F3) Second leading relation: `k - (k - 1) = 1` for all `k ≥ 1`. -/
theorem f3_relation_2 (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
  linarith

/-- (F3) Fifth logarithmic drop relation: `k*(w - u) + (k - 1)*d = g - z` for `k ≥ 1`. -/
theorem f3_relation_3 (k : ℕ) (hk : 1 ≤ k) (a z g : ℝ) :
    (k : ℝ) * (wVal k (k : ℝ)⁻¹ a z g - uVal k a z) + ((k - 1 : ℕ) : ℝ) * dVal k a z = g - z := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [wVal]
  field_simp [hk0]
  ring

/-- (F7) Exact first-extension second-drop identity: `z' = z + u + d = -z^2 - a`. -/
theorem f7_first_drop_eq (k : ℕ) (hk : 1 ≤ k) (a z : ℝ) :
    z + uVal k a z + dVal k a z = -(z ^ 2) - a := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
  have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  simp only [uVal, dVal, hk1, hk2]
  ring

/-- (F7) Strict negativity of first-extension second drop `z' = -z^2 - a < 0` for `a > 0`
(in particular for both `a = 1` and `a = 2`). -/
theorem f7_first_drop_neg (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) (z : ℝ) :
    z + uVal k a z + dVal k a z < 0 := by
  rw [f7_first_drop_eq k hk a z]
  nlinarith [sq_nonneg z]

/-- (F7) Exact two-step second-drop identity: `2z' - z = -2z^2 - z - 2a`. -/
theorem f7_second_drop_eq (k : ℕ) (hk : 1 ≤ k) (a z : ℝ) :
    2 * (z + uVal k a z + dVal k a z) - z = -2 * z ^ 2 - z - 2 * a := by
  rw [f7_first_drop_eq k hk a z]
  ring

/-- (F7) Strict negativity of two-step second drop `2z' - z = -2z^2 - z - 2a < 0` for `a ≥ 1`
(in particular for both `a = 1` and `a = 2`). -/
theorem f7_second_drop_neg (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (ha : 1 ≤ a) (z : ℝ) :
    2 * (z + uVal k a z + dVal k a z) - z < 0 := by
  rw [f7_second_drop_eq k hk a z]
  nlinarith [sq_nonneg (z + 1 / 4)]

/-- **Normal-form covering at `32 → 44`**: Any real `(Q, D, w')` extension with arbitrary constant
`q0 : ℝ` in `Q` equals `ext32to44PolyOf (1/3) a p` for an explicit `p : Fin 41 → ℝ`. -/
theorem ext32to44_gauge_covering (a z q0 : ℝ) (qLow : Fin 28 → ℝ)
    (dParams : Fin 5 → ℝ) (wParams : Fin 7 → ℝ) :
    ∃ p : Fin 41 → ℝ,
      QPolyFull 32 z q0 qLow * DPoly 3 (3 : ℝ)⁻¹ a z (qLow ⟨26, by omega⟩) dParams +
        linCombB3 (3 : ℝ)⁻¹ a z (qLow ⟨26, by omega⟩) wParams =
      ext32to44PolyOf (3 : ℝ)⁻¹ a p := by
  let g := qLow ⟨26, by omega⟩
  let dVec : Fin 7 → ℝ := ![dParams 0, dParams 1, dParams 2, dParams 3, dParams 4, 1, 0]
  let wShift : Fin 7 → ℝ := fun j => wParams j + q0 * dVec j
  let p : Fin 41 → ℝ := fun i =>
    if h0 : i.val = 0 then z
    else if h1 : i.val ≤ 28 then qLow ⟨i.val - 1, by omega⟩
    else if h2 : i.val ≤ 33 then dParams ⟨i.val - 29, by omega⟩
    else wShift ⟨i.val - 34, by omega⟩
  refine ⟨p, ?_⟩
  have hQ : QPolyFull 32 z q0 qLow = QPolyFull 32 z 0 qLow + C q0 := by
    simp only [QPolyFull, map_zero, add_zero]
    ring
  have hD : DPoly 3 (3 : ℝ)⁻¹ a z g dParams = linCombB3 (3 : ℝ)⁻¹ a z g dVec :=
    DPoly_eq_linCombB3 (3 : ℝ)⁻¹ a z g dParams
  have hw : linCombB3 (3 : ℝ)⁻¹ a z g wParams + C q0 * DPoly 3 (3 : ℝ)⁻¹ a z g dParams =
      linCombB3 (3 : ℝ)⁻¹ a z g wShift := by
    rw [hD]
    simp only [linCombB3, wShift, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_mul]
    ring
  have hp0 : p 0 = z := rfl
  have hpg : p 27 = g := rfl
  have hpq : (fun j : Fin 28 => p ⟨j.val + 1, by omega⟩) = qLow := by
    funext j; dsimp only [p]
    have h2 : j.val + 1 ≤ 28 := by omega
    simp [h2]
  have hpd : (fun j : Fin 5 => p ⟨j.val + 29, by omega⟩) = dParams := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 29 ≤ 28) := by omega
    have h3 : j.val + 29 ≤ 33 := by omega
    simp [h2, h3]
  have hpw : (fun j : Fin 7 => p ⟨j.val + 34, by omega⟩) = wShift := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 34 ≤ 28) := by omega
    have h3 : ¬ (j.val + 34 ≤ 33) := by omega
    simp [h2, h3]
  dsimp only [ext32to44PolyOf]
  rw [hp0, hpg, hpq, hpd, hpw, ← hw, hQ]
  ring

/-- **Normal-form covering at `44 → 56`**: Any real `(Q, D, w')` extension with arbitrary constant
`q0 : ℝ` in `Q` equals `ext44to56PolyOf (1/4) a p` for an explicit `p : Fin 54 → ℝ`. -/
theorem ext44to56_gauge_covering (a z q0 : ℝ) (qLow : Fin 40 → ℝ)
    (dParams : Fin 5 → ℝ) (wParams : Fin 8 → ℝ) :
    ∃ p : Fin 54 → ℝ,
      QPolyFull 44 z q0 qLow * DPoly 4 (4 : ℝ)⁻¹ a z (qLow ⟨38, by omega⟩) dParams +
        linCombB4 (4 : ℝ)⁻¹ a z (qLow ⟨38, by omega⟩) wParams =
      ext44to56PolyOf (4 : ℝ)⁻¹ a p := by
  let g := qLow ⟨38, by omega⟩
  let dVec : Fin 8 → ℝ := ![dParams 0, dParams 1, dParams 2, dParams 3, dParams 4, 1, 0, 0]
  let wShift : Fin 8 → ℝ := fun j => wParams j + q0 * dVec j
  let p : Fin 54 → ℝ := fun i =>
    if h0 : i.val = 0 then z
    else if h1 : i.val ≤ 40 then qLow ⟨i.val - 1, by omega⟩
    else if h2 : i.val ≤ 45 then dParams ⟨i.val - 41, by omega⟩
    else wShift ⟨i.val - 46, by omega⟩
  refine ⟨p, ?_⟩
  have hQ : QPolyFull 44 z q0 qLow = QPolyFull 44 z 0 qLow + C q0 := by
    simp only [QPolyFull, map_zero, add_zero]
    ring
  have hD : DPoly 4 (4 : ℝ)⁻¹ a z g dParams = linCombB4 (4 : ℝ)⁻¹ a z g dVec :=
    DPoly_eq_linCombB4 (4 : ℝ)⁻¹ a z g dParams
  have hw : linCombB4 (4 : ℝ)⁻¹ a z g wParams + C q0 * DPoly 4 (4 : ℝ)⁻¹ a z g dParams =
      linCombB4 (4 : ℝ)⁻¹ a z g wShift := by
    rw [hD]
    simp only [linCombB4, wShift, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_mul]
    ring
  have hp0 : p 0 = z := rfl
  have hpg : p 39 = g := rfl
  have hpq : (fun j : Fin 40 => p ⟨j.val + 1, by omega⟩) = qLow := by
    funext j; dsimp only [p]
    have h2 : j.val + 1 ≤ 40 := by omega
    simp [h2]
  have hpd : (fun j : Fin 5 => p ⟨j.val + 41, by omega⟩) = dParams := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 41 ≤ 40) := by omega
    have h3 : j.val + 41 ≤ 45 := by omega
    simp [h2, h3]
  have hpw : (fun j : Fin 8 => p ⟨j.val + 46, by omega⟩) = wShift := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 46 ≤ 40) := by omega
    have h3 : ¬ (j.val + 46 ≤ 45) := by omega
    simp [h2, h3]
  dsimp only [ext44to56PolyOf]
  rw [hp0, hpg, hpq, hpd, hpw, ← hw, hQ]
  ring

/-- **Normal-form covering at two-step `32 → 44 → 56`** (accounting for constant shifts at BOTH
stages, `41 + 5 + 8 - 1 = 53` parameters): any two-step prescribed-history extension with arbitrary
constants `q1_0` in `Q1` and `w1_0` in `w1` equals `ext32to44to56PolyOf (1/3) a p` for an explicit
`p : Fin 53 → ℝ`. -/
theorem ext32to44to56_gauge_covering (a z q1_0 : ℝ) (qLow : Fin 28 → ℝ)
    (d1Params : Fin 5 → ℝ) (w1Params : Fin 7 → ℝ)
    (d2Params : Fin 5 → ℝ) (w2B3 : Fin 7 → ℝ) (w2Q1 : ℝ) :
    ∃ p : Fin 53 → ℝ,
      let g := qLow ⟨26, by omega⟩
      let Q1Full := QPolyFull 32 z q1_0 qLow
      let D1 := DPoly 3 (3 : ℝ)⁻¹ a z g d1Params
      let w1 := linCombB3 (3 : ℝ)⁻¹ a z g w1Params
      let Q2 := Q1Full * D1 + w1
      let D2 := DPoly 3 (3 : ℝ)⁻¹ a z g d2Params
      let w2 := linCombB3 (3 : ℝ)⁻¹ a z g w2B3 + C w2Q1 * Q1Full
      Q2 * D2 + w2 = ext32to44to56PolyOf (3 : ℝ)⁻¹ a p := by
  let g := qLow ⟨26, by omega⟩
  let d1Vec : Fin 7 → ℝ := ![d1Params 0, d1Params 1, d1Params 2, d1Params 3, d1Params 4, 1, 0]
  let d2Vec : Fin 7 → ℝ := ![d2Params 0, d2Params 1, d2Params 2, d2Params 3, d2Params 4, 1, 0]
  let w1Shift : Fin 7 → ℝ := fun j => w1Params j + q1_0 * d1Vec j
  let c2 : ℝ := w1Shift 0
  let w2B3Shift : Fin 7 → ℝ := fun j =>
    w2B3 j + c2 * d2Vec j + (if j.val = 0 then w2Q1 * q1_0 else 0)
  let p : Fin 53 → ℝ := fun i =>
    if h0 : i.val = 0 then z
    else if h1 : i.val ≤ 28 then qLow ⟨i.val - 1, by omega⟩
    else if h2 : i.val ≤ 33 then d1Params ⟨i.val - 29, by omega⟩
    else if h3 : i.val ≤ 39 then w1Shift ⟨i.val - 33, by omega⟩
    else if h4 : i.val ≤ 44 then d2Params ⟨i.val - 40, by omega⟩
    else if h5 : i.val ≤ 51 then w2B3Shift ⟨i.val - 45, by omega⟩
    else w2Q1
  refine ⟨p, ?_⟩
  dsimp only
  have hQ1 : QPolyFull 32 z q1_0 qLow = QPolyFull 32 z 0 qLow + C q1_0 := by
    simp only [QPolyFull, map_zero, add_zero]; ring
  have hD1 : DPoly 3 (3 : ℝ)⁻¹ a z g d1Params = linCombB3 (3 : ℝ)⁻¹ a z g d1Vec :=
    DPoly_eq_linCombB3 (3 : ℝ)⁻¹ a z g d1Params
  have hD2 : DPoly 3 (3 : ℝ)⁻¹ a z g d2Params = linCombB3 (3 : ℝ)⁻¹ a z g d2Vec :=
    DPoly_eq_linCombB3 (3 : ℝ)⁻¹ a z g d2Params
  let w1NoConst : Fin 7 → ℝ := fun j => if j.val = 0 then 0 else w1Shift j
  have hw1 : linCombB3 (3 : ℝ)⁻¹ a z g w1Params + C q1_0 * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params =
      linCombB3 (3 : ℝ)⁻¹ a z g w1NoConst + C c2 := by
    rw [hD1]
    have hsplit : linCombB3 (3 : ℝ)⁻¹ a z g w1Shift =
        linCombB3 (3 : ℝ)⁻¹ a z g w1NoConst + C c2 := by
      simp only [linCombB3, Fin.sum_univ_succ, Fin.sum_univ_zero, w1NoConst, basisB3,
        Fin.val_zero, ↓reduceIte, map_zero, zero_add, add_zero, mul_one,
        Fin.val_succ, Nat.succ_ne_zero]
      simp only [c2]
      ring
    rw [← hsplit]
    simp only [linCombB3, w1Shift, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_mul]
    ring
  have hw2 : linCombB3 (3 : ℝ)⁻¹ a z g w2B3 + C c2 * DPoly 3 (3 : ℝ)⁻¹ a z g d2Params +
      C w2Q1 * C q1_0 = linCombB3 (3 : ℝ)⁻¹ a z g w2B3Shift := by
    rw [hD2]
    have hconst : C w2Q1 * C q1_0 =
        ∑ j : Fin 7, C (if j.val = 0 then w2Q1 * q1_0 else 0) * basisB3 (3 : ℝ)⁻¹ a z g j := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, basisB3, Fin.val_zero, ↓reduceIte,
        Fin.val_succ, Nat.succ_ne_zero, map_zero, zero_mul, add_zero, mul_one, map_mul]
    rw [hconst]
    simp only [linCombB3, w2B3Shift, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, map_mul]
    ring
  have hp0 : p 0 = z := rfl
  have hpg : p 27 = g := rfl
  have hpq : (fun j : Fin 28 => p ⟨j.val + 1, by omega⟩) = qLow := by
    funext j; dsimp only [p]
    have h2 : j.val + 1 ≤ 28 := by omega
    simp [h2]
  have hpd1 : (fun j : Fin 5 => p ⟨j.val + 29, by omega⟩) = d1Params := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 29 ≤ 28) := by omega
    have h3 : j.val + 29 ≤ 33 := by omega
    simp [h2, h3]
  have hpw1 : (fun j : Fin 7 => if h : j.val = 0 then 0 else p ⟨j.val + 33, by omega⟩) = w1NoConst := by
    funext j; dsimp only [w1NoConst]
    by_cases hj : j.val = 0
    · simp [hj]
    · simp only [hj, ↓reduceDIte, ↓reduceIte, p]
      have h2 : ¬ (j.val + 33 ≤ 28) := by omega
      have h3 : ¬ (j.val + 33 ≤ 33) := by omega
      have h4 : j.val + 33 ≤ 39 := by omega
      simp [h2, h3, h4]
  have hpd2 : (fun j : Fin 5 => p ⟨j.val + 40, by omega⟩) = d2Params := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 40 ≤ 28) := by omega
    have h3 : ¬ (j.val + 40 ≤ 33) := by omega
    have h4 : ¬ (j.val + 40 ≤ 39) := by omega
    have h5 : j.val + 40 ≤ 44 := by omega
    simp [h2, h3, h4, h5]
  have hpw2 : (fun j : Fin 7 => p ⟨j.val + 45, by omega⟩) = w2B3Shift := by
    funext j; dsimp only [p]
    have h2 : ¬ (j.val + 45 ≤ 28) := by omega
    have h3 : ¬ (j.val + 45 ≤ 33) := by omega
    have h4 : ¬ (j.val + 45 ≤ 39) := by omega
    have h5 : ¬ (j.val + 45 ≤ 44) := by omega
    have h6 : j.val + 45 ≤ 51 := by omega
    simp [h2, h3, h4, h5, h6]
  have hp52 : p 52 = w2Q1 := rfl
  dsimp only [ext32to44to56PolyOf]
  rw [hp0, hpg, hpq, hpd1, hpw1, hpd2, hpw2, hp52, ← hw2, hQ1]
  have hstep :
      (QPolyFull 32 z 0 qLow + C q1_0) * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params +
          linCombB3 (3 : ℝ)⁻¹ a z g w1Params =
        QPolyFull 32 z 0 qLow * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params +
          linCombB3 (3 : ℝ)⁻¹ a z g w1NoConst + C c2 := by
    calc
      (QPolyFull 32 z 0 qLow + C q1_0) * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params +
          linCombB3 (3 : ℝ)⁻¹ a z g w1Params
        = QPolyFull 32 z 0 qLow * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params +
            (linCombB3 (3 : ℝ)⁻¹ a z g w1Params + C q1_0 * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params) := by ring
      _ = QPolyFull 32 z 0 qLow * DPoly 3 (3 : ℝ)⁻¹ a z g d1Params +
            linCombB3 (3 : ℝ)⁻¹ a z g w1NoConst + C c2 := by rw [hw1]; ring
  rw [hstep]
  ring

end RealIdentitiesAndGauge

section PolynomialMapsAndThinImages

/-- Real normalized extension map `32 → 44`: `ℝ^41 → ℝ^42`. -/
noncomputable def ext32to44Real (a : ℝ) (x : Fin 41 → ℝ) : Fin 42 → ℝ :=
  extractTarget 44 (ext32to44PolyOf (3 : ℝ)⁻¹ a x)

/-- Multivariate polynomial representation of `ext32to44Real a`. -/
noncomputable def ext32to44MvPoly (a : ℝ) : Fin 42 → MvPolynomial (Fin 41) ℝ :=
  extractTarget 44 (ext32to44PolyOf (MvPolynomial.C (3 : ℝ)⁻¹) (MvPolynomial.C a) MvPolynomial.X)

lemma eval_ext32to44MvPoly (a : ℝ) (x : Fin 41 → ℝ) (i : Fin 42) :
    MvPolynomial.eval x (ext32to44MvPoly a i) = ext32to44Real a x i := by
  dsimp only [ext32to44MvPoly, ext32to44Real]
  rw [← extractTarget_map (MvPolynomial.eval x), map_ext32to44PolyOf]
  simp

/-- **Thin Image at `32 → 44` (`41 < 42`)**: The closure of the normalized real image of the
`32 → 44` one-step extension map has empty interior in `ℝ^42` (for both `a = 1` and `a = 2`). -/
theorem ext32to44_thin_image (a : ℝ) :
    interior (closure (Set.range (ext32to44Real a))) = ∅ := by
  have hfun : ext32to44Real a = fun x i => MvPolynomial.eval x (ext32to44MvPoly a i) := by
    funext x i; exact (eval_ext32to44MvPoly a x i).symm
  rw [hfun]
  exact thin_closure_range_of_lt (by decide : 41 < 42) (ext32to44MvPoly a)

/-- Real normalized extension map `44 → 56`: `ℝ^54 → ℝ^54`. -/
noncomputable def ext44to56Real (a : ℝ) (x : Fin 54 → ℝ) : Fin 54 → ℝ :=
  extractTarget 56 (ext44to56PolyOf (4 : ℝ)⁻¹ a x)

/-- Multivariate polynomial representation of `ext44to56Real a`. -/
noncomputable def ext44to56MvPoly (a : ℝ) : Fin 54 → MvPolynomial (Fin 54) ℝ :=
  extractTarget 56 (ext44to56PolyOf (MvPolynomial.C (4 : ℝ)⁻¹) (MvPolynomial.C a) MvPolynomial.X)

lemma eval_ext44to56MvPoly (a : ℝ) (x : Fin 54 → ℝ) (i : Fin 54) :
    MvPolynomial.eval x (ext44to56MvPoly a i) = ext44to56Real a x i := by
  dsimp only [ext44to56MvPoly, ext44to56Real]
  rw [← extractTarget_map (MvPolynomial.eval x), map_ext44to56PolyOf]
  simp

/-- Real normalized two-step prescribed-history extension map `32 → 44 → 56`: `ℝ^53 → ℝ^54`. -/
noncomputable def ext32to44to56Real (a : ℝ) (x : Fin 53 → ℝ) : Fin 54 → ℝ :=
  extractTarget 56 (ext32to44to56PolyOf (3 : ℝ)⁻¹ a x)

/-- Multivariate polynomial representation of `ext32to44to56Real a`. -/
noncomputable def ext32to44to56MvPoly (a : ℝ) : Fin 54 → MvPolynomial (Fin 53) ℝ :=
  extractTarget 56 (ext32to44to56PolyOf (MvPolynomial.C (3 : ℝ)⁻¹) (MvPolynomial.C a) MvPolynomial.X)

lemma eval_ext32to44to56MvPoly (a : ℝ) (x : Fin 53 → ℝ) (i : Fin 54) :
    MvPolynomial.eval x (ext32to44to56MvPoly a i) = ext32to44to56Real a x i := by
  dsimp only [ext32to44to56MvPoly, ext32to44to56Real]
  rw [← extractTarget_map (MvPolynomial.eval x), map_ext32to44to56PolyOf]
  simp

/-- **Thin Image at two-step `32 → 44 → 56` (`53 < 54`)**: The closure of the normalized real image
of the two-step prescribed-history extension map has empty interior in `ℝ^54`
(for both `a = 1` and `a = 2`). -/
theorem ext32to44to56_thin_image (a : ℝ) :
    interior (closure (Set.range (ext32to44to56Real a))) = ∅ := by
  have hfun : ext32to44to56Real a = fun x i => MvPolynomial.eval x (ext32to44to56MvPoly a i) := by
    funext x i; exact (eval_ext32to44to56MvPoly a x i).symm
  rw [hfun]
  exact thin_closure_range_of_lt (by decide : 53 < 54) (ext32to44to56MvPoly a)

end PolynomialMapsAndThinImages

end Ch10Closure.IsolatedGapModel
