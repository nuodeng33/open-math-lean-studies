import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 10, §10.8.2 (pp. 263–267): Pair Obstruction Guards & Margin Soundness

Formalizes:
1. The exact head guard expressions from §10.8.2 (D1), (D4), (D5), (D6):
   `h = w - u*e - v*d + 2*d*e`, `2*w + h - u*v`, `α`, `β`, `det (D6)`.
2. Exact verification of the published genuine two-position witness on p. 267:
   `H = X^8 + X^3`, `L = X^4`, `T = H*L`, `F = T^2`, `G = T*(H + L + X^2 + X)`,
   including `h = 1`, `2*w + h - u*v = 3`, `A = B = -1`, `(C, D, I, J) = (1, 1, 2, 3)`,
   `α = β = 1/2`, `k = -17/512`, `m = -31/32`, `det (D6) = 31/32`,
   and all four strict published margins `|2w + h - uv| > 9/10`, `|A| > 12/100`,
   `|B| > 6/100`, `|det (D6)| > 4/10000`.
3. The exact interval-enclosure margin soundness theorem matching `PairGuardMargins.lean`
   (`scaledMargin_abs` and `pair_guard_margins_from_enclosure`) for any certified box.
-/

namespace Ch10Closure.PairGuardsExact

open Polynomial Matrix

/-- Head guard `h = w - u*e - v*d + 2*d*e` from §10.8.2, p. 261. -/
def headH (u v w d e : ℝ) : ℝ := w - u * e - v * d + 2 * d * e

/-- Third guard expression `2*w + h - u*v` from (D1), p. 263. -/
def thirdGuard (u v w d e : ℝ) : ℝ := 2 * w + headH u v w d e - u * v

/-- Exact relation `χ = 2*(2*w + h - u*v)/9` on the weak locus (p. 268). -/
noncomputable def weakChi (u v w d e : ℝ) : ℝ := 2 * thirdGuard u v w d e / 9

/-- Exact formulas (D4) for `α, β` from p. 264. -/
noncomputable def alphaD4 (d e A B D : ℝ) : ℝ := d - (D + d * B + e * A) / (2 * B)
noncomputable def betaD4 (d e A B D : ℝ) : ℝ := e - (D + d * B + e * A) / (2 * A)

/-- Exact 3×3 matrix (D6) from §10.8.2, p. 265:
columns `(A, B, m)^T`, `(u - d - α, v - e - β, 0)^T`, `(I + α*C + β*B, J + α*D + β*C, k)^T`. -/
def matrixD6 (u v d e A B C D I J α β k m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A, u - d - α, I + α * C + β * B;
     B, v - e - β, J + α * D + β * C;
     m, 0,         k]

/-! ### Exact genuine two-position witness (Monograph §10.8.2, p. 267) -/

noncomputable def witnessH : Polynomial ℝ := X ^ 8 + X ^ 3
noncomputable def witnessL : Polynomial ℝ := X ^ 4
noncomputable def witnessT : Polynomial ℝ := witnessH * witnessL
noncomputable def witnessF : Polynomial ℝ := witnessT ^ 2
noncomputable def witnessG : Polynomial ℝ := witnessT * (witnessH + witnessL + X ^ 2 + X)

/-- Verify the exact Laurent expansion
`F / G = X^4 - 1 - X^-2 - X^-3 + X^-4 + X^-5 + 2 X^-6 + 3 X^-7 + O(X^-8)`
on the p. 267 witness by checking the exact polynomial identity
`F * X^7 - G * (X^11 - X^7 - X^5 - X^4 + X^3 + X^2 + 2*X + 3) = O(X^19)`
(every coefficient of degree ≥ 20 vanishes). -/
theorem witness_laurent_identity :
    let Q := witnessF * X ^ 7 -
      witnessG * (X ^ 11 - X ^ 7 - X ^ 5 - X ^ 4 + X ^ 3 + X ^ 2 + C (2 : ℝ) * X + C (3 : ℝ))
    ∀ n : ℕ, 20 ≤ n → Q.coeff n = 0 := by
  intro Q n hn
  have hQ : Q = X ^ 19 - C (3 : ℝ) * X ^ 17 - C (7 : ℝ) * X ^ 16 - C (6 : ℝ) * X ^ 15 -
      C (4 : ℝ) * X ^ 14 - C (3 : ℝ) * X ^ 13 - C (3 : ℝ) * X ^ 12 - C (7 : ℝ) * X ^ 11 -
      C (6 : ℝ) * X ^ 10 - C (5 : ℝ) * X ^ 9 - C (3 : ℝ) * X ^ 8 := by
    dsimp only [Q, witnessF, witnessG, witnessT, witnessH, witnessL]
    have h2 : (C (2 : ℝ) : Polynomial ℝ) = 2 := map_ofNat C 2
    have h3 : (C (3 : ℝ) : Polynomial ℝ) = 3 := map_ofNat C 3
    have h4 : (C (4 : ℝ) : Polynomial ℝ) = 4 := map_ofNat C 4
    have h5 : (C (5 : ℝ) : Polynomial ℝ) = 5 := map_ofNat C 5
    have h6 : (C (6 : ℝ) : Polynomial ℝ) = 6 := map_ofNat C 6
    have h7 : (C (7 : ℝ) : Polynomial ℝ) = 7 := map_ofNat C 7
    rw [h2, h3, h4, h5, h6, h7]
    ring
  rw [hQ]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have h19 : n ≠ 19 := by omega
  have h17 : n ≠ 17 := by omega
  have h16 : n ≠ 16 := by omega
  have h15 : n ≠ 15 := by omega
  have h14 : n ≠ 14 := by omega
  have h13 : n ≠ 13 := by omega
  have h12 : n ≠ 12 := by omega
  have h11 : n ≠ 11 := by omega
  have h10 : n ≠ 10 := by omega
  have h9 : n ≠ 9 := by omega
  have h8 : n ≠ 8 := by omega
  simp [h19, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8]

/-- Exact p. 267 witness values and all four published strict margins:
`|2w + h - uv| > 0.9`, `|A| > 0.12`, `|B| > 0.06`, `|det (D6)| > 0.0004`. -/
theorem witness_p267_exact_values_and_margins :
    let u : ℝ := 0
    let v : ℝ := 0
    let w : ℝ := 1
    let d : ℝ := 0
    let e : ℝ := 0
    let A : ℝ := -1
    let B : ℝ := -1
    let C : ℝ := 1
    let D : ℝ := 1
    let I : ℝ := 2
    let J : ℝ := 3
    let α := alphaD4 d e A B D
    let β := betaD4 d e A B D
    let k : ℝ := -17 / 512
    let m : ℝ := -31 / 32
    headH u v w d e = 1 ∧
    thirdGuard u v w d e = 3 ∧
    α = 1 / 2 ∧
    β = 1 / 2 ∧
    (matrixD6 u v d e A B C D I J α β k m).det = 31 / 32 ∧
    (9 / 10 : ℝ) < |thirdGuard u v w d e| ∧
    (12 / 100 : ℝ) < |A| ∧
    (6 / 100 : ℝ) < |B| ∧
    (4 / 10000 : ℝ) < |(matrixD6 u v d e A B C D I J α β k m).det| := by
  dsimp only [headH, thirdGuard, alphaD4, betaD4, matrixD6]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [Matrix.det_fin_three]
    norm_num
  · rw [Matrix.det_fin_three]
    norm_num

/-! ### Exact interval-enclosure margin soundness matching `PairGuardMargins.lean` -/

/-- Soundness of the scaled margin predicate `q * x - r > 0 ∨ -q * x - r > 0`
used in `PairGuardMargins.lean`. -/
theorem scaledMargin_abs {x q r : ℝ} (hq : 0 ≤ q)
    (h : 0 < q * x - r ∨ 0 < -q * x - r) : r < q * |x| := by
  rcases h with hp | hp
  · have h1 : q * x ≤ |q * x| := le_abs_self (q * x)
    rw [abs_mul, abs_of_nonneg hq] at h1
    linarith
  · have h1 : -(q * x) ≤ |q * x| := neg_le_abs (q * x)
    rw [abs_mul, abs_of_nonneg hq] at h1
    linarith

/-- Exact reduction from the four `PairGuardMargins.lean` scaled-margin checks
`(5, 1)` on `χ = 2(2w + h - uv)/9`, `(25, 3)` on `A`, `(50, 3)` on `B`,
and `(2500, 1)` on `det (D6)` to the four literal p. 266 inequalities. -/
theorem pair_guard_margins_from_enclosure {u v w d e A B detD6 : ℝ}
    (hchi : 0 < 5 * weakChi u v w d e - 1 ∨ 0 < -5 * weakChi u v w d e - 1)
    (hA : 0 < 25 * A - 3 ∨ 0 < -25 * A - 3)
    (hB : 0 < 50 * B - 3 ∨ 0 < -50 * B - 3)
    (hD : 0 < 2500 * detD6 - 1 ∨ 0 < -2500 * detD6 - 1) :
    (9 / 10 : ℝ) < |thirdGuard u v w d e| ∧
    (12 / 100 : ℝ) < |A| ∧
    (6 / 100 : ℝ) < |B| ∧
    (4 / 10000 : ℝ) < |detD6| := by
  have hc' : (1 : ℝ) < 5 * |weakChi u v w d e| :=
    scaledMargin_abs (by norm_num) (by simpa [neg_mul] using hchi)
  have hA' : (3 : ℝ) < 25 * |A| :=
    scaledMargin_abs (by norm_num) (by simpa [neg_mul] using hA)
  have hB' : (3 : ℝ) < 50 * |B| :=
    scaledMargin_abs (by norm_num) (by simpa [neg_mul] using hB)
  have hD' : (1 : ℝ) < 2500 * |detD6| :=
    scaledMargin_abs (by norm_num) (by simpa [neg_mul] using hD)
  rw [weakChi, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)] at hc'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Ch10Closure.PairGuardsExact
