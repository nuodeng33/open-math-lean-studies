import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Chapter 10, §10.8 (pp. 260–261): First-Factor Derivative Minor = -4032

Formalizes the exact published first-factor polynomial map
`F = H^2 (L^2 + s L + t) + H R + S` with `R, S ∈ Π_6` at the monograph witness
`s = t = 1`, `H = X^8 + X^6 + X^5 + 2 X^4 + 3 X^3 + X^2 + X`,
`L = X^4 + 2 X^2 + 5 X`, `R = X^6 + X^5 + X^4 + X^3 + 2 X^2 + X`,
proves exact real partial derivatives on rows `0..22` in the exact published column order
(`S_0..S_6`, `R_0..R_6`, `t`, `s`, `H_1..H_6`, `e`), and proves in the Lean kernel
that the 23×23 Jacobian determinant equals `-4032`.
-/

namespace Ch10Closure.FirstFactorMinor

open Polynomial Matrix

/-! ### Computable integer polynomial arithmetic for kernel verification -/

/-- Dense integer polynomial represented as a list of coefficients (ascending degree). -/
def zAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zAdd p q

def zScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (c * ·)

def zMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zAdd (zScale a q) (0 :: zMul p q)

def zShift : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => 0 :: zShift n p

def zCoeff (p : List ℤ) (i : ℕ) : ℤ :=
  p.getD i 0

noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: p => C a + X * toPoly p

private lemma toPoly_zAdd (p q : List ℤ) : toPoly (zAdd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => simp [zAdd, toPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [zAdd, toPoly]
    | cons b q =>
      simp only [zAdd, toPoly, ih, map_add]
      ring

private lemma toPoly_zScale (c : ℤ) (p : List ℤ) : toPoly (zScale c p) = C c * toPoly p := by
  induction p with
  | nil => simp [zScale, toPoly]
  | cons a p ih =>
    simp only [zScale, List.map_cons, toPoly, map_mul]
    rw [show List.map (c * ·) p = zScale c p from rfl, ih]
    ring

private lemma toPoly_zMul (p q : List ℤ) : toPoly (zMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [zMul, toPoly]
  | cons a p ih =>
    simp only [zMul, toPoly_zAdd, toPoly_zScale, toPoly, ih, map_zero, zero_add]
    ring

private lemma toPoly_zShift (n : ℕ) (p : List ℤ) : toPoly (zShift n p) = toPoly p * X ^ n := by
  induction n with
  | zero => simp [zShift]
  | succ n ih =>
    simp only [zShift, toPoly, ih, map_zero, zero_add, pow_succ]
    ring

private lemma coeff_toPoly (p : List ℤ) (i : ℕ) : (toPoly p).coeff i = zCoeff p i := by
  induction p generalizing i with
  | nil => simp [toPoly, zCoeff]
  | cons a p ih =>
    cases i with
    | zero => simp [toPoly, zCoeff]
    | succ i => simp only [toPoly, zCoeff, List.getD_cons_succ, Polynomial.coeff_add,
        Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul, ih]

/-- Computable coefficient lists for `H0`, `L0`, `R0`. -/
def H0_list : List ℤ := [0, 1, 1, 3, 2, 1, 1, 0, 1]
def L0_list : List ℤ := [0, 5, 2, 0, 1]
def R0_list : List ℤ := [0, 1, 2, 1, 1, 1, 1]

/-- Exact integer witness `H` from Monograph §10.8, p. 260. -/
noncomputable def H0 : Polynomial ℤ :=
  X ^ 8 + X ^ 6 + X ^ 5 + C 2 * X ^ 4 + C 3 * X ^ 3 + X ^ 2 + X

/-- Exact integer witness `L` from Monograph §10.8, p. 260. -/
noncomputable def L0 : Polynomial ℤ :=
  X ^ 4 + C 2 * X ^ 2 + C 5 * X

/-- Exact integer witness `R` from Monograph §10.8, p. 260. -/
noncomputable def R0 : Polynomial ℤ :=
  X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + C 2 * X ^ 2 + X

private lemma toPoly_H0 : toPoly H0_list = H0 := by
  simp only [H0_list, toPoly, H0, map_zero, map_one]
  have h2 : (C (2 : ℤ) : Polynomial ℤ) = 2 := by simp
  have h3 : (C (3 : ℤ) : Polynomial ℤ) = 3 := by simp
  rw [h2, h3]
  ring

private lemma toPoly_L0 : toPoly L0_list = L0 := by
  simp only [L0_list, toPoly, L0, map_zero, map_one]
  have h2 : (C (2 : ℤ) : Polynomial ℤ) = 2 := by simp
  have h5 : (C (5 : ℤ) : Polynomial ℤ) = 5 := by simp
  rw [h2, h5]
  ring

private lemma toPoly_R0 : toPoly R0_list = R0 := by
  simp only [R0_list, toPoly, R0, map_zero, map_one]
  have h2 : (C (2 : ℤ) : Polynomial ℤ) = 2 := by simp
  rw [h2]
  ring

/-- Computable list for each of the 23 derivative column polynomials. -/
def colList (j : Fin 23) : List ℤ :=
  if j.val < 7 then zShift j.val [1]
  else if j.val < 14 then zShift (j.val - 7) H0_list
  else if j.val = 14 then zMul H0_list H0_list
  else if j.val = 15 then zMul (zMul H0_list H0_list) L0_list
  else if j.val < 22 then
    zShift (j.val - 15)
      (zAdd (zMul (zScale 2 H0_list) (zAdd (zAdd (zMul L0_list L0_list) L0_list) [1])) R0_list)
  else
    zShift 1 (zMul (zMul H0_list H0_list) (zAdd (zScale 2 L0_list) [1]))

/-- The 23 exact integer derivative column polynomials in monograph order. -/
noncomputable def colPoly (j : Fin 23) : Polynomial ℤ :=
  if j.val < 7 then X ^ j.val
  else if j.val < 14 then H0 * X ^ (j.val - 7)
  else if j.val = 14 then H0 ^ 2
  else if j.val = 15 then H0 ^ 2 * L0
  else if j.val < 22 then (C 2 * H0 * (L0 ^ 2 + L0 + 1) + R0) * X ^ (j.val - 15)
  else H0 ^ 2 * (C 2 * L0 + 1) * X

private lemma toPoly_colList (j : Fin 23) : toPoly (colList j) = colPoly j := by
  unfold colList colPoly
  split_ifs
  · simp [toPoly_zShift, toPoly]
  · simp [toPoly_zShift, toPoly_H0]
  · simp [toPoly_zMul, toPoly_H0, sq]
  · simp [toPoly_zMul, toPoly_H0, toPoly_L0, sq]
  · simp [toPoly_zShift, toPoly_zAdd, toPoly_zMul, toPoly_zScale, toPoly_H0, toPoly_L0,
      toPoly_R0, toPoly, sq]
  · simp [toPoly_zShift, toPoly_zAdd, toPoly_zMul, toPoly_zScale, toPoly_H0, toPoly_L0,
      toPoly, sq]

/-- The exact 23×23 integer derivative matrix on rows `0..22`. -/
noncomputable def firstFactorMatrix23 : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j => (colPoly j).coeff i.val

/-- Exact real 23-parameter first-factor map `F(p) = H^2 (L^2 + s L + t) + H R + S`
in the exact published column order:
- `0..6`: coefficients of `S` in ascending degree `0..6`,
- `7..13`: coefficients of `R` in ascending degree `0..6`,
- `14`: `t`,
- `15`: `s`,
- `16..21`: the six entries of `H` in ascending degree `1..6`,
- `22`: the linear coefficient `e` of `L = X^4 + 2 X^2 + e X`. -/
noncomputable def firstFactorS (p : Fin 23 → ℝ) : Polynomial ℝ :=
  ∑ k : Fin 7, C (p ⟨k.val, by omega⟩) * X ^ k.val

noncomputable def firstFactorR (p : Fin 23 → ℝ) : Polynomial ℝ :=
  ∑ k : Fin 7, C (p ⟨7 + k.val, by omega⟩) * X ^ k.val

noncomputable def firstFactorH (p : Fin 23 → ℝ) : Polynomial ℝ :=
  X ^ 8 + ∑ k : Fin 6, C (p ⟨16 + k.val, by omega⟩) * X ^ (k.val + 1)

noncomputable def firstFactorL (p : Fin 23 → ℝ) : Polynomial ℝ :=
  X ^ 4 + C (2 : ℝ) * X ^ 2 + C (p ⟨22, by omega⟩) * X

noncomputable def firstFactorPoly (p : Fin 23 → ℝ) : Polynomial ℝ :=
  (firstFactorH p) ^ 2 *
    ((firstFactorL p) ^ 2 + C (p ⟨15, by omega⟩) * firstFactorL p + C (p ⟨14, by omega⟩)) +
    firstFactorH p * firstFactorR p + firstFactorS p

/-- Exact witness parameter vector `p0 : Fin 23 → ℝ` matching §10.8, p. 260. -/
def witnessParams : Fin 23 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0,
    0, 1, 2, 1, 1, 1, 1,
    1, 1,
    1, 1, 3, 2, 1, 1,
    5]

private lemma C_two_R : (C (2 : ℝ) : Polynomial ℝ) = 2 := map_ofNat C 2
private lemma C_three_R : (C (3 : ℝ) : Polynomial ℝ) = 3 := map_ofNat C 3
private lemma C_five_R : (C (5 : ℝ) : Polynomial ℝ) = 5 := map_ofNat C 5

private lemma witness_H : firstFactorH witnessParams = H0.map (Int.castRingHom ℝ) := by
  unfold firstFactorH H0 witnessParams
  simp [Fin.sum_univ_six, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, C_two_R, C_three_R]
  ring

private lemma witness_L : firstFactorL witnessParams = L0.map (Int.castRingHom ℝ) := by
  unfold firstFactorL L0 witnessParams
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, C_two_R, C_five_R]

private lemma witness_R : firstFactorR witnessParams = R0.map (Int.castRingHom ℝ) := by
  unfold firstFactorR R0 witnessParams
  simp [Fin.sum_univ_seven, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, C_two_R]
  ring

private lemma hasDerivAt_quad (a b d c : ℝ) :
    HasDerivAt (fun τ : ℝ => a + b * (τ - c) + d * (τ - c) ^ 2) b c := by
  have h1 : HasDerivAt (fun τ : ℝ => τ - c) 1 c := (hasDerivAt_id c).sub_const c
  have h2 : HasDerivAt (fun τ : ℝ => b * (τ - c)) (b * 1) c := h1.const_mul b
  have h3 : HasDerivAt (fun τ : ℝ => (τ - c) ^ 2) (2 * (c - c) ^ 1 * 1) c := h1.pow 2
  have h4 : HasDerivAt (fun τ : ℝ => d * (τ - c) ^ 2) (d * (2 * (c - c) ^ 1 * 1)) c :=
    h3.const_mul d
  have h5 := (h2.const_add a).add h4
  convert h5 using 1
  ring

private lemma coeff_update_linear (P0 Q : Polynomial ℝ) (c : ℝ) (i : ℕ) :
    HasDerivAt (fun τ : ℝ => (P0 + C (τ - c) * Q).coeff i) (Q.coeff i) c := by
  have h := hasDerivAt_quad (P0.coeff i) (Q.coeff i) 0 c
  convert h using 1
  ext τ
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  ring

private lemma coeff_update_quad (P0 Q1 Q2 : Polynomial ℝ) (c : ℝ) (i : ℕ) :
    HasDerivAt (fun τ : ℝ => (P0 + C (τ - c) * Q1 + C ((τ - c) ^ 2) * Q2).coeff i)
      (Q1.coeff i) c := by
  have h := hasDerivAt_quad (P0.coeff i) (Q1.coeff i) (Q2.coeff i) c
  convert h using 1
  ext τ
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  ring

private lemma fin_ne_of_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private lemma firstFactorS_update (j : Fin 23) (τ : ℝ) :
    firstFactorS (Function.update witnessParams j τ) =
      firstFactorS witnessParams +
        if j.val < 7 then C (τ - witnessParams j) * X ^ j.val else 0 := by
  unfold firstFactorS
  by_cases hj : j.val < 7
  · simp only [hj, ↓reduceIte]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin 7)]
    · simp [Function.update_self, sub_mul, map_sub]
    · intro k _ hk
      have hne : (⟨k.val, by omega⟩ : Fin 23) ≠ j := by
        apply fin_ne_of_val_ne
        intro hv
        exact hk (Fin.ext hv)
      simp only [Function.update_of_ne hne, sub_self]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : (⟨k.val, by omega⟩ : Fin 23) ≠ j :=
      fin_ne_of_val_ne (by dsimp; omega)
    simp only [Function.update_of_ne hne]

private lemma firstFactorR_update (j : Fin 23) (τ : ℝ) :
    firstFactorR (Function.update witnessParams j τ) =
      firstFactorR witnessParams +
        if 7 ≤ j.val ∧ j.val < 14 then C (τ - witnessParams j) * X ^ (j.val - 7) else 0 := by
  unfold firstFactorR
  by_cases hj : 7 ≤ j.val ∧ j.val < 14
  · simp only [hj, and_self, ↓reduceIte]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (⟨j.val - 7, by omega⟩ : Fin 7)]
    · have hidx : (⟨7 + (j.val - 7), by omega⟩ : Fin 23) = j := Fin.ext (by dsimp; omega)
      simp [hidx, Function.update_self, sub_mul, map_sub]
    · intro k _ hk
      have hne : (⟨7 + k.val, by omega⟩ : Fin 23) ≠ j := by
        apply fin_ne_of_val_ne
        intro hv
        dsimp at hv
        exact hk (Fin.ext (by dsimp; omega))
      simp only [Function.update_of_ne hne, sub_self]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : (⟨7 + k.val, by omega⟩ : Fin 23) ≠ j :=
      fin_ne_of_val_ne (by dsimp; omega)
    simp only [Function.update_of_ne hne]

private lemma firstFactorH_update (j : Fin 23) (τ : ℝ) :
    firstFactorH (Function.update witnessParams j τ) =
      firstFactorH witnessParams +
        if 16 ≤ j.val ∧ j.val < 22 then C (τ - witnessParams j) * X ^ (j.val - 15) else 0 := by
  unfold firstFactorH
  by_cases hj : 16 ≤ j.val ∧ j.val < 22
  · simp only [hj, and_self, ↓reduceIte]
    rw [add_assoc]
    congr 1
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (⟨j.val - 16, by omega⟩ : Fin 6)]
    · have hidx : (⟨16 + (j.val - 16), by omega⟩ : Fin 23) = j := Fin.ext (by dsimp; omega)
      have hexp : j.val - 16 + 1 = j.val - 15 := by omega
      rw [hidx, hexp, Function.update_self]
      simp [sub_mul, map_sub]
    · intro k _ hk
      have hne : (⟨16 + k.val, by omega⟩ : Fin 23) ≠ j := by
        apply fin_ne_of_val_ne
        intro hv
        dsimp at hv
        exact hk (Fin.ext (by dsimp; omega))
      simp only [Function.update_of_ne hne, sub_self]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceIte, add_zero]
    apply congrArg (X ^ 8 + ·)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.update_of_ne (fin_ne_of_val_ne (by dsimp; omega))]

private lemma firstFactorL_update (j : Fin 23) (τ : ℝ) :
    firstFactorL (Function.update witnessParams j τ) =
      firstFactorL witnessParams +
        if j.val = 22 then C (τ - witnessParams j) * X else 0 := by
  unfold firstFactorL
  by_cases hj : j.val = 22
  · have hidx : (⟨22, by omega⟩ : Fin 23) = j := Fin.ext (by dsimp; omega)
    simp only [hj, ↓reduceIte, hidx, Function.update_self, map_sub]
    ring
  · have hne : (⟨22, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
    simp only [hj, ↓reduceIte, add_zero, Function.update_of_ne hne]

/-- Exact partial derivative theorem: for every row `i : Fin 23` and column `j : Fin 23`,
the real partial derivative of `(firstFactorPoly p).coeff i` at `witnessParams` along
coordinate `j` equals `(firstFactorMatrix23 i j : ℝ)`. -/
theorem hasDerivAt_firstFactorCoord (i j : Fin 23) :
    HasDerivAt (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val)
      (firstFactorMatrix23 i j : ℝ) (witnessParams j) := by
  have hcast : (firstFactorMatrix23 i j : ℝ) = ((colPoly j).map (Int.castRingHom ℝ)).coeff i.val := by
    simp [firstFactorMatrix23, Polynomial.coeff_map]
  rw [hcast]
  by_cases h0 : j.val < 7
  · have hcol : (colPoly j).map (Int.castRingHom ℝ) = X ^ j.val := by
      simp [colPoly, h0]
    rw [hcol]
    have hEq : (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val) =
        (fun τ : ℝ => (firstFactorPoly witnessParams + C (τ - witnessParams j) * X ^ j.val).coeff i.val) := by
      ext τ
      have hne14 : (⟨14, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
      have hne15 : (⟨15, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
      have hn1 : ¬(7 ≤ j.val ∧ j.val < 14) := by omega
      have hn2 : ¬(16 ≤ j.val ∧ j.val < 22) := by omega
      have hn3 : j.val ≠ 22 := by omega
      simp only [firstFactorPoly, firstFactorS_update, firstFactorR_update,
        firstFactorH_update, firstFactorL_update, Function.update_of_ne hne14,
        Function.update_of_ne hne15, h0, hn1, hn2, hn3, ↓reduceIte, add_zero]
      ring_nf
    rw [hEq]
    exact coeff_update_linear _ _ _ _
  · by_cases h1 : j.val < 14
    · have hcol : (colPoly j).map (Int.castRingHom ℝ) =
          firstFactorH witnessParams * X ^ (j.val - 7) := by
        simp [colPoly, h0, h1, witness_H]
      rw [hcol]
      have hEq : (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val) =
          (fun τ : ℝ => (firstFactorPoly witnessParams +
            C (τ - witnessParams j) * (firstFactorH witnessParams * X ^ (j.val - 7))).coeff i.val) := by
        ext τ
        have hne14 : (⟨14, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
        have hne15 : (⟨15, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
        have hy1 : 7 ≤ j.val ∧ j.val < 14 := by omega
        have hn2 : ¬(16 ≤ j.val ∧ j.val < 22) := by omega
        have hn3 : j.val ≠ 22 := by omega
        simp only [firstFactorPoly, firstFactorS_update, firstFactorR_update,
          firstFactorH_update, firstFactorL_update, Function.update_of_ne hne14,
          Function.update_of_ne hne15, h0, hy1, and_self, hn2, hn3, ↓reduceIte, add_zero]
        ring_nf
      rw [hEq]
      exact coeff_update_linear _ _ _ _
    · by_cases h2 : j.val = 14
      · have hcol : (colPoly j).map (Int.castRingHom ℝ) = (firstFactorH witnessParams) ^ 2 := by
          simp [colPoly, h2, witness_H]
        rw [hcol]
        have hEq : (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val) =
            (fun τ : ℝ => (firstFactorPoly witnessParams +
              C (τ - witnessParams j) * (firstFactorH witnessParams) ^ 2).coeff i.val) := by
          ext τ
          have h14 : (⟨14, by omega⟩ : Fin 23) = j := Fin.ext (by dsimp; omega)
          have hne15 : (⟨15, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
          have hn1 : ¬(7 ≤ j.val ∧ j.val < 14) := by omega
          have hn2 : ¬(16 ≤ j.val ∧ j.val < 22) := by omega
          have hn3 : j.val ≠ 22 := by omega
          simp only [firstFactorPoly, firstFactorS_update, firstFactorR_update,
            firstFactorH_update, firstFactorL_update, h14, Function.update_self,
            Function.update_of_ne hne15, h0, hn1, hn2, hn3, ↓reduceIte, add_zero, map_sub]
          ring_nf
        rw [hEq]
        exact coeff_update_linear _ _ _ _
      · by_cases h3 : j.val = 15
        · have hcol : (colPoly j).map (Int.castRingHom ℝ) =
              (firstFactorH witnessParams) ^ 2 * firstFactorL witnessParams := by
            simp [colPoly, h3, witness_H, witness_L]
          rw [hcol]
          have hEq : (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val) =
              (fun τ : ℝ => (firstFactorPoly witnessParams +
                C (τ - witnessParams j) *
                  ((firstFactorH witnessParams) ^ 2 * firstFactorL witnessParams)).coeff i.val) := by
            ext τ
            have hne14 : (⟨14, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
            have h15 : (⟨15, by omega⟩ : Fin 23) = j := Fin.ext (by dsimp; omega)
            have hn1 : ¬(7 ≤ j.val ∧ j.val < 14) := by omega
            have hn2 : ¬(16 ≤ j.val ∧ j.val < 22) := by omega
            have hn3 : j.val ≠ 22 := by omega
            simp only [firstFactorPoly, firstFactorS_update, firstFactorR_update,
              firstFactorH_update, firstFactorL_update, Function.update_of_ne hne14,
              h15, Function.update_self, h0, hn1, hn2, hn3, ↓reduceIte, add_zero, map_sub]
            ring_nf
          rw [hEq]
          exact coeff_update_linear _ _ _ _
        · by_cases h4 : j.val < 22
          · have hcol : (colPoly j).map (Int.castRingHom ℝ) =
                (C (2 : ℝ) * firstFactorH witnessParams *
                  ((firstFactorL witnessParams) ^ 2 + firstFactorL witnessParams + 1) +
                  firstFactorR witnessParams) * X ^ (j.val - 15) := by
              simp [colPoly, h0, h1, h2, h3, h4, witness_H, witness_L, witness_R, C_two_R]
            rw [hcol]
            have hEq : (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val) =
                (fun τ : ℝ => (firstFactorPoly witnessParams +
                  C (τ - witnessParams j) *
                    ((C (2 : ℝ) * firstFactorH witnessParams *
                      ((firstFactorL witnessParams) ^ 2 + firstFactorL witnessParams + 1) +
                      firstFactorR witnessParams) * X ^ (j.val - 15)) +
                  C ((τ - witnessParams j) ^ 2) *
                    (((firstFactorL witnessParams) ^ 2 + firstFactorL witnessParams + 1) *
                      (X ^ (j.val - 15)) ^ 2)).coeff i.val) := by
              ext τ
              have hne14 : (⟨14, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
              have hne15 : (⟨15, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
              have h14v : witnessParams ⟨14, by omega⟩ = 1 := by simp [witnessParams]
              have h15v : witnessParams ⟨15, by omega⟩ = 1 := by simp [witnessParams]
              have hn1 : ¬(7 ≤ j.val ∧ j.val < 14) := by omega
              have hy2 : 16 ≤ j.val ∧ j.val < 22 := by omega
              have hn3 : j.val ≠ 22 := by omega
              simp only [firstFactorPoly, firstFactorS_update, firstFactorR_update,
                firstFactorH_update, firstFactorL_update, Function.update_of_ne hne14,
                Function.update_of_ne hne15, h14v, h15v, h0, hn1, hy2, and_self, hn3, ↓reduceIte,
                add_zero, map_one, one_mul, map_pow, map_sub, C_two_R]
              ring_nf
            rw [hEq]
            exact coeff_update_quad _ _ _ _ _
          · have h22 : j.val = 22 := by omega
            have hcol : (colPoly j).map (Int.castRingHom ℝ) =
                (firstFactorH witnessParams) ^ 2 *
                  (C (2 : ℝ) * firstFactorL witnessParams + 1) * X := by
              simp [colPoly, h0, h1, h2, h3, h4, witness_H, witness_L, C_two_R]
            rw [hcol]
            have hEq : (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val) =
                (fun τ : ℝ => (firstFactorPoly witnessParams +
                  C (τ - witnessParams j) *
                    ((firstFactorH witnessParams) ^ 2 *
                      (C (2 : ℝ) * firstFactorL witnessParams + 1) * X) +
                  C ((τ - witnessParams j) ^ 2) *
                    ((firstFactorH witnessParams) ^ 2 * X ^ 2)).coeff i.val) := by
              ext τ
              have hne14 : (⟨14, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
              have hne15 : (⟨15, by omega⟩ : Fin 23) ≠ j := fin_ne_of_val_ne (by dsimp; omega)
              have h14v : witnessParams ⟨14, by omega⟩ = 1 := by simp [witnessParams]
              have h15v : witnessParams ⟨15, by omega⟩ = 1 := by simp [witnessParams]
              have hn0 : ¬(j.val < 7) := by omega
              have hn1 : ¬(7 ≤ j.val ∧ j.val < 14) := by omega
              have hn2 : ¬(16 ≤ j.val ∧ j.val < 22) := by omega
              simp only [firstFactorPoly, firstFactorS_update, firstFactorR_update,
                firstFactorH_update, firstFactorL_update, Function.update_of_ne hne14,
                Function.update_of_ne hne15, h14v, h15v, hn0, hn1, hn2, ↓reduceIte,
                add_zero, map_one, one_mul, map_pow, map_sub, C_two_R]
              simp only [h22, ↓reduceIte]
              ring_nf
            rw [hEq]
            exact coeff_update_quad _ _ _ _ _

/-! ### Exact kernel-verified LU certificate for `det(firstFactorMatrix23) = -4032` -/

private def dL_arr : Array ℤ := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 2, 1, 22, 10494, 5247000, 1999, 1646734221000, 683, 1284]
private def dU_arr : Array ℤ := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 66, 954, 159000, 1748125500, 411683555250, 562359736471500, 2406899672098020]

private def L_arr : Array (Array ℤ) :=
#[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, -29, 22, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3339, -572, 10494, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 954000, -440000, -2901591, 5247000, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2000, 1999, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74851555500, -34522730000, -31287950199, 722454183000, 2538278226000, 1646734221000, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -157, 683, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -683, 1284]
]

private def U_arr : Array (Array ℤ) :=
#[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 198, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 0, 6, 15, 924, 2862, 0, 0, 0, 0, 2406899672098020],
  #[0, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 21, 36, 4686, 13356, 477000, 0, 0, 0, 28882796065176240],
  #[0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 1, 1, 0, 0, 30, 117, 8514, 67734, 2226000, 5244376500, 0, 0, 74613889835038620],
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 1, 1, 0, 45, 195, 15510, 123066, 11289000, 24473757000, 1235050665750, 0, 211807171144625760],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 1, 36, 351, 13332, 258534, 37365000, 225508189500, 29229532422750, 7873036310601000, 505448931140584200],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 1, 1, 48, 291, 17886, 224190, 20511000, 124116910500, 5763569773500, 1687079209414500, 349000452454212900],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -2, 1, 2, -12, 15, -5742, -31482, 22578000, 286692582000, 47343608853750, 38240462080062000, 243096866881900020],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 2, 4, 9, 312, 2574, 144054, 54696000, 760434592500, 144089244337500, 110784868084885500, 762987196055072340],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 3, 5, 33, 537, 9306, 264258, 83952000, 1113555943500, 255655487810250, 242939406155688000, 1256401628835166440],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 48, 735, 14190, 361566, 103986000, 1435211035500, 338815565970750, 395338894739464500, 1636691777026653600],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -10, -86, -3278, -49926, -18444000, -258139865500, -37188747824250, -18182964812578500, -215818670598122460],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 38, -187, -3975, 2544000, 49238868250, 33277754049375, 94382709104466750, 152035829287524930],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 66, 660, 20988, 3498000, 129361287000, 41991722635500, 70857326795409000, 134786381637489120],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1431, 49131, 477000, 61263852750, -14015953767375, -132384594326631750, -172530944677208070],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4000, 503000, 637681000, -5067936764000, 11853175661393000, -6559684640938000],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -317841, -548911407, -2555731510992, -5057863469824671, -8905528786762674],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -549186000, 1559825536500, 7311520535715000, 10345213598132160],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3581909149500, -9198342695916000, -21907386187439940],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2114406739764000, -222012707675220],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -118095544659015]
]

private def M_arr : Array (Array ℤ) :=
#[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 0, 2, 5, 14, 3, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 7, 12, 71, 14, 3, 0, 0, 0, 12],
  #[0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 1, 1, 0, 0, 10, 39, 129, 71, 14, 3, 0, 0, 31],
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 3, 1, 1, 0, 15, 65, 235, 129, 71, 14, 3, 0, 88],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 3, 1, 1, 16, 97, 271, 235, 129, 71, 14, 3, 145],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 1, 12, 117, 202, 271, 235, 129, 71, 14, 210],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 12, 102, 184, 202, 271, 235, 129, 71, 246],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 7, 99, 126, 184, 202, 271, 235, 129, 216],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 8, 75, 102, 126, 184, 202, 271, 235, 205],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 5, 66, 74, 102, 126, 184, 202, 271, 158],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 53, 22, 74, 102, 126, 184, 202, 137],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 27, 22, 22, 74, 102, 126, 184, 108],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 10, 22, 22, 74, 102, 126, 56],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 0, 10, 22, 22, 74, 102, 44],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 2, 0, 10, 22, 22, 74, 19],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 10, 22, 22, 14],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 10, 22, 8],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 10, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]
]

private def dL_vec (i : Fin 23) : ℤ := dL_arr.getD i.val 0
private def dU_vec (j : Fin 23) : ℤ := dU_arr.getD j.val 0
private def L_mat : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j => (L_arr.getD i.val #[]).getD j.val 0
private def U_mat : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j => (U_arr.getD i.val #[]).getD j.val 0
private def M_mat : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j => (M_arr.getD i.val #[]).getD j.val 0

private def swapPerm : Equiv.Perm (Fin 23) :=
  Equiv.swap ⟨7, by omega⟩ ⟨8, by omega⟩

private lemma M_eq_colList : ∀ i j : Fin 23, M_mat i j = zCoeff (colList j) i.val := by
  change ∀ i j : Fin 23, (M_arr.getD i.val #[]).getD j.val 0 = zCoeff (colList j) i.val
  decide +kernel

private lemma M_eq_firstFactor : M_mat = firstFactorMatrix23 := by
  ext i j
  rw [M_eq_colList i j]
  simp only [firstFactorMatrix23, Matrix.of_apply, ← toPoly_colList, coeff_toPoly]

private lemma L_lower_check : ∀ i j : Fin 23, i < j → L_mat i j = 0 := by
  change ∀ i j : Fin 23, i < j → (L_arr.getD i.val #[]).getD j.val 0 = 0
  decide +kernel

private lemma L_lower : L_mat.IsLowerTriangular := by
  intro i j hij
  exact L_lower_check i j hij

private lemma U_upper_check : ∀ i j : Fin 23, j < i → U_mat i j = 0 := by
  change ∀ i j : Fin 23, j < i → (U_arr.getD i.val #[]).getD j.val 0 = 0
  decide +kernel

private lemma U_upper : U_mat.IsUpperTriangular := by
  intro i j hij
  exact U_upper_check i j hij

private lemma LU_eq_scaled_PM :
    Matrix.diagonal dL_vec * M_mat.submatrix swapPerm id * Matrix.diagonal dU_vec =
      L_mat * U_mat := by
  ext i j
  revert i j
  decide +kernel

private lemma det_L_eq : ∏ i : Fin 23, L_mat i i = ∏ i : Fin 23, dL_vec i := by
  decide +kernel

private lemma det_U_eq : ∏ i : Fin 23, U_mat i i = 4032 * ∏ i : Fin 23, dU_vec i := by
  decide +kernel

private lemma prod_dL_ne_zero : (∏ i : Fin 23, dL_vec i) ≠ 0 := by
  decide +kernel

private lemma prod_dU_ne_zero : (∏ i : Fin 23, dU_vec i) ≠ 0 := by
  decide +kernel

/-- Exact published §10.8 (pp. 260–261) first-factor 23×23 derivative minor = -4032. -/
theorem first_factor_derivative_minor_eq_neg_4032 :
    firstFactorMatrix23.det = -4032 := by
  rw [← M_eq_firstFactor]
  have hdet := congrArg Matrix.det LU_eq_scaled_PM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal,
    Matrix.det_permute,
    Matrix.det_of_isLowerTriangular L_mat L_lower,
    Matrix.det_of_isUpperTriangular U_upper,
    det_L_eq, det_U_eq] at hdet
  have hsign : Equiv.Perm.sign swapPerm = -1 := by
    simp [swapPerm]
  rw [hsign] at hdet
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hdet
  have hL0 : (∏ i : Fin 23, dL_vec i) ≠ 0 := prod_dL_ne_zero
  have hU0 : (∏ i : Fin 23, dU_vec i) ≠ 0 := prod_dU_ne_zero
  have hmul : ((∏ i : Fin 23, dL_vec i) * (∏ i : Fin 23, dU_vec i)) * (-M_mat.det) =
      ((∏ i : Fin 23, dL_vec i) * (∏ i : Fin 23, dU_vec i)) * 4032 := by
    linarith only [hdet]
  have hne : (∏ i : Fin 23, dL_vec i) * (∏ i : Fin 23, dU_vec i) ≠ 0 := mul_ne_zero hL0 hU0
  have hneg : -M_mat.det = 4032 := mul_left_cancel₀ hne hmul
  omega

/-- Real Jacobian determinant of `firstFactorPoly` at `witnessParams` equals `-4032` (hence nonzero). -/
theorem first_factor_real_jacobian_det :
    (Matrix.of fun i j : Fin 23 =>
      deriv (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val)
        (witnessParams j)).det = -4032 := by
  have hmat :
      (Matrix.of fun i j : Fin 23 =>
        deriv (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val)
          (witnessParams j)) =
      (Int.castRingHom ℝ).mapMatrix firstFactorMatrix23 := by
    ext i j
    simp [(hasDerivAt_firstFactorCoord i j).deriv]
  rw [hmat, ← RingHom.map_det, first_factor_derivative_minor_eq_neg_4032]
  norm_num

theorem first_factor_real_jacobian_det_ne_zero :
    (Matrix.of fun i j : Fin 23 =>
      deriv (fun τ : ℝ => (firstFactorPoly (Function.update witnessParams j τ)).coeff i.val)
        (witnessParams j)).det ≠ 0 := by
  rw [first_factor_real_jacobian_det]
  norm_num

end Ch10Closure.FirstFactorMinor
