module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Ch6Upper.BoxAnalyticInverse
public import Mathlib.Tactic
public import Spectra.Extension

/-!
# Equal-Head Transition & `H`-Chart Real Factorization (`EIGHT-55.md` §§1, 4, pp. 121–123)

Proves:
1. **Two-way equal-head theorem (Eq. 1)**:
   - Forward: `A_± = (M ± l L - F ∓ l G)(M ± l L + F ± l G)` with `l^2 = c > 0`
     yields `(A_+ + A_-)/2 = M^2 - F^2 + c(L^2 - G^2)` and `(A_+ - A_-)/(4l) = M L - F G`.
   - Converse: any two products `f₁ g₁`, `f₂ g₂` whose means `mᵢ = (fᵢ + gᵢ)/2` satisfy
     `(m₁ - m₂).coeff k = 2 l` (`l > 0`) are put in exact `A_±` form via
     `M = (m₁ + m₂)/2`, `L = (m₁ - m₂)/(2l)`, `F = (d₁ + d₂)/2`, `G = (d₁ - d₂)/(2l)`.
2. **Two-way `H`-chart fourth-gate factorization (Eq. 4)**:
   - Given `t, a, h9, h8, h7, h6, h3 : ℝ` and `Q = X^4 + t X^3`, `R = X^5 + a X^3`,
     `H = X^10 + h9 X^9 + h8 X^8 + h7 X^7 + h6 X^6 + h3 X^3`,
     `H` equals `reduce_old ((R + c Q + b₁ X^2 + u X)(R + d Q + b₂ X^2 + v X))`
     for some real `(c, d, b₁, b₂, u, v)` **if and only if**
     `Δ = h9^2 - 4 h8 + 4 t h9 + 8 a ≥ 0`.
   - Explicit repeated-root-safe unit-slope construction `b₁ = (β - 1 + (c - d)(a + t^2))/2`.
-/

@[expose] public section

namespace Ch6Upper.Eight55

open Polynomial MultiplicationBudget

noncomputable section

/-! ### 1. Two-Way Equal-Head Transition (Eq. 1) -/

/-- Forward equal-head identities: two products `A_+`, `A_-` span `P` and `D`. -/
theorem equalHead_forward (M L F G : ℝ[X]) (c l : ℝ) (hl : l ^ 2 = c) (hl0 : l ≠ 0) :
    let Aplus := (M + C l * L - F - C l * G) * (M + C l * L + F + C l * G)
    let Aminus := (M - C l * L - F + C l * G) * (M - C l * L + F - C l * G)
    C (1 / 2 : ℝ) * (Aplus + Aminus) = M ^ 2 - F ^ 2 + C c * (L ^ 2 - G ^ 2) ∧
    C (1 / (4 * l)) * (Aplus - Aminus) = M * L - F * G := by
  dsimp only
  have hcl : C l * C l = C c := by rw [← map_mul, ← sq, hl]
  have h2 : C (1 / 2 : ℝ) * (C (2 : ℝ) : ℝ[X]) = 1 := by
    rw [← map_mul]; norm_num
  have h4 : C (1 / (4 * l)) * C (4 * l) = 1 := by
    rw [← map_mul, one_div_mul_cancel (mul_ne_zero (by norm_num) hl0), map_one]
  constructor
  · have hexp :
        (M + C l * L - F - C l * G) * (M + C l * L + F + C l * G) +
        (M - C l * L - F + C l * G) * (M - C l * L + F - C l * G) =
        C (2 : ℝ) * (M ^ 2 - F ^ 2 + (C l * C l) * (L ^ 2 - G ^ 2)) := by
      have hC2 : (C (2 : ℝ) : ℝ[X]) = 2 := by rw [map_ofNat]
      rw [hC2]; ring
    rw [hexp, hcl, ← mul_assoc, h2, one_mul]
  · have hexp :
        (M + C l * L - F - C l * G) * (M + C l * L + F + C l * G) -
        (M - C l * L - F + C l * G) * (M - C l * L + F - C l * G) =
        C (4 * l) * (M * L - F * G) := by
      have hC4 : C (4 * l) = 4 * C l := by rw [map_mul, map_ofNat]
      rw [hC4]; ring
    rw [hexp, ← mul_assoc, h4, one_mul]

/-- Converse equal-head identity: any two products `f₁ g₁` and `f₂ g₂` can be rewritten
in exact `A_±` form for any `l ≠ 0`. -/
theorem equalHead_converse (f₁ g₁ f₂ g₂ : ℝ[X]) (l : ℝ) (hl0 : l ≠ 0) :
    let m₁ := C (1 / 2 : ℝ) * (f₁ + g₁)
    let d₁ := C (1 / 2 : ℝ) * (f₁ - g₁)
    let m₂ := C (1 / 2 : ℝ) * (f₂ + g₂)
    let d₂ := C (1 / 2 : ℝ) * (f₂ - g₂)
    let M := C (1 / 2 : ℝ) * (m₁ + m₂)
    let L := C (1 / (2 * l)) * (m₁ - m₂)
    let F := C (1 / 2 : ℝ) * (d₁ + d₂)
    let G := C (1 / (2 * l)) * (d₁ - d₂)
    (M + C l * L - F - C l * G) * (M + C l * L + F + C l * G) = f₁ * g₁ ∧
    (M - C l * L - F + C l * G) * (M - C l * L + F - C l * G) = f₂ * g₂ ∧
    C (1 / 2 : ℝ) * (f₁ * g₁ + f₂ * g₂) = M ^ 2 - F ^ 2 + C (l ^ 2) * (L ^ 2 - G ^ 2) ∧
    C (1 / (4 * l)) * (f₁ * g₁ - f₂ * g₂) = M * L - F * G := by
  dsimp only
  have hll : C l * C (1 / (2 * l)) = C (1 / 2 : ℝ) := by
    rw [← map_mul]; congr 1; field_simp
  have hhalf : (C (1 / 2 : ℝ) : ℝ[X]) + C (1 / 2 : ℝ) = 1 := by
    rw [← map_add]; norm_num
  have hm1 : C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)) +
      C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂))) =
      C (1 / 2 : ℝ) * (f₁ + g₁) := by
    rw [← mul_assoc, hll]; linear_combination (C (1 / 2 : ℝ) * (f₁ + g₁)) * hhalf
  have hm2 : C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)) -
      C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂))) =
      C (1 / 2 : ℝ) * (f₂ + g₂) := by
    rw [← mul_assoc, hll]; linear_combination (C (1 / 2 : ℝ) * (f₂ + g₂)) * hhalf
  have hd1 : C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)) +
      C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂))) =
      C (1 / 2 : ℝ) * (f₁ - g₁) := by
    rw [← mul_assoc, hll]; linear_combination (C (1 / 2 : ℝ) * (f₁ - g₁)) * hhalf
  have hd2 : C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)) -
      C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂))) =
      C (1 / 2 : ℝ) * (f₂ - g₂) := by
    rw [← mul_assoc, hll]; linear_combination (C (1 / 2 : ℝ) * (f₂ - g₂)) * hhalf
  have hA1 : (C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)) +
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂))) -
        C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)) -
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂)))) *
      (C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)) +
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂))) +
        C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)) +
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂)))) = f₁ * g₁ := by
    have hL : ∀ a b c d : ℝ[X], a + b - c - d = (a + b) - (c + d) := fun _ _ _ _ => by ring
    have hR : ∀ a b c d : ℝ[X], a + b + c + d = (a + b) + (c + d) := fun _ _ _ _ => by ring
    rw [hL, hR, hm1, hd1]
    have h4 : (C (1 / 2 : ℝ) : ℝ[X]) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by rw [← map_mul]; norm_num
    have h1 : (C (1 / 4 : ℝ) : ℝ[X]) * 4 = 1 := by
      have : (4 : ℝ[X]) = C 4 := by rw [map_ofNat]
      rw [this, ← map_mul]; norm_num
    calc (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₁ - g₁)) *
           (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₁ - g₁))
        = (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) * (4 * (f₁ * g₁)) := by ring
      _ = (C (1 / 4 : ℝ) * 4) * (f₁ * g₁) := by rw [h4]; ring
      _ = f₁ * g₁ := by rw [h1, one_mul]
  have hA2 : (C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)) -
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂))) -
        C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)) +
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂)))) *
      (C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)) -
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂))) +
        C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)) -
        C l * (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂)))) = f₂ * g₂ := by
    have hL : ∀ a b c d : ℝ[X], a - b - c + d = (a - b) - (c - d) := fun _ _ _ _ => by ring
    have hR : ∀ a b c d : ℝ[X], a - b + c - d = (a - b) + (c - d) := fun _ _ _ _ => by ring
    rw [hL, hR, hm2, hd2]
    have h4 : (C (1 / 2 : ℝ) : ℝ[X]) * C (1 / 2 : ℝ) = C (1 / 4 : ℝ) := by rw [← map_mul]; norm_num
    have h1 : (C (1 / 4 : ℝ) : ℝ[X]) * 4 = 1 := by
      have : (4 : ℝ[X]) = C 4 := by rw [map_ofNat]
      rw [this, ← map_mul]; norm_num
    calc (C (1 / 2 : ℝ) * (f₂ + g₂) - C (1 / 2 : ℝ) * (f₂ - g₂)) *
           (C (1 / 2 : ℝ) * (f₂ + g₂) + C (1 / 2 : ℝ) * (f₂ - g₂))
        = (C (1 / 2 : ℝ) * C (1 / 2 : ℝ)) * (4 * (f₂ * g₂)) := by ring
      _ = (C (1 / 4 : ℝ) * 4) * (f₂ * g₂) := by rw [h4]; ring
      _ = f₂ * g₂ := by rw [h1, one_mul]
  have hfwd := equalHead_forward
    (C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ + g₁) + C (1 / 2 : ℝ) * (f₂ + g₂)))
    (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ + g₁) - C (1 / 2 : ℝ) * (f₂ + g₂)))
    (C (1 / 2 : ℝ) * (C (1 / 2 : ℝ) * (f₁ - g₁) + C (1 / 2 : ℝ) * (f₂ - g₂)))
    (C (1 / (2 * l)) * (C (1 / 2 : ℝ) * (f₁ - g₁) - C (1 / 2 : ℝ) * (f₂ - g₂)))
    (l ^ 2) l rfl hl0
  rw [hA1, hA2] at hfwd
  exact ⟨hA1, hA2, hfwd.1, hfwd.2⟩

/-! ### 2. Two-Way `H`-Chart Real Factorization Theorem (Eq. 4, `EIGHT-55.md` §4) -/

def Qpoly (t : ℝ) : ℝ[X] := X ^ 4 + C t * X ^ 3
def Rpoly (a : ℝ) : ℝ[X] := X ^ 5 + C a * X ^ 3
def Hpoly (h9 h8 h7 h6 h3 : ℝ) : ℝ[X] :=
  X ^ 10 + C h9 * X ^ 9 + C h8 * X ^ 8 + C h7 * X ^ 7 + C h6 * X ^ 6 + C h3 * X ^ 3

def Hdisc (t a h9 h8 : ℝ) : ℝ := h9 ^ 2 - 4 * h8 + 4 * t * h9 + 8 * a

/-- Stripping the old basis `{R, Q, X^2, X}` from a polynomial of degree `≤ 10`. -/
def reduceOldH (t a : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P - C (P.coeff 5) * Rpoly a - C (P.coeff 4) * Qpoly t - C (P.coeff 2) * X ^ 2 - C (P.coeff 1) * X

/-- Two-way characterization of the fourth-gate real factorization `H = reduceOldH ((R + c Q + b₁ S + u X)(R + d Q + b₂ S + v X))`:
it exists over `ℝ` **if and only if** `Hdisc t a h9 h8 ≥ 0`, with the repeated-root-safe unit-slope
explicit formula `b₁ = (β - 1 + (c - d)(a + t^2))/2`. -/
theorem H_real_factorization_iff (t a h9 h8 h7 h6 h3 : ℝ) :
    (∃ c d b₁ b₂ u v : ℝ,
      reduceOldH t a ((Rpoly a + C c * Qpoly t + C b₁ * X ^ 2 + C u * X) *
                      (Rpoly a + C d * Qpoly t + C b₂ * X ^ 2 + C v * X)) =
        Hpoly h9 h8 h7 h6 h3) ↔
    0 ≤ Hdisc t a h9 h8 := by
  have hprod_coeffs : ∀ c d b₁ b₂ u v : ℝ,
      let P := (Rpoly a + C c * Qpoly t + C b₁ * X ^ 2 + C u * X) *
               (Rpoly a + C d * Qpoly t + C b₂ * X ^ 2 + C v * X)
      let A₁ := a + t * c
      let A₂ := a + t * d
      P = X ^ 10 + C (c + d) * X ^ 9 + C (A₁ + A₂ + c * d) * X ^ 8 +
          C (b₁ + b₂ + c * A₂ + d * A₁) * X ^ 7 +
          C (u + v + c * b₂ + d * b₁ + A₁ * A₂) * X ^ 6 +
          C (c * v + d * u + A₁ * b₂ + A₂ * b₁) * X ^ 5 +
          C (b₁ * b₂ + A₁ * v + A₂ * u) * X ^ 4 +
          C (b₁ * v + b₂ * u) * X ^ 3 +
          C (u * v) * X ^ 2 := by
    intro c d b₁ b₂ u v
    dsimp only [Rpoly, Qpoly]
    simp only [map_add, map_mul]
    ring
  have hred_eq : ∀ c d b₁ b₂ u v : ℝ,
      let A₁ := a + t * c
      let A₂ := a + t * d
      let c5 := c * v + d * u + A₁ * b₂ + A₂ * b₁
      let c4 := b₁ * b₂ + A₁ * v + A₂ * u
      reduceOldH t a ((Rpoly a + C c * Qpoly t + C b₁ * X ^ 2 + C u * X) *
                      (Rpoly a + C d * Qpoly t + C b₂ * X ^ 2 + C v * X)) =
      X ^ 10 + C (c + d) * X ^ 9 + C (A₁ + A₂ + c * d) * X ^ 8 +
      C (b₁ + b₂ + c * A₂ + d * A₁) * X ^ 7 +
      C (u + v + c * b₂ + d * b₁ + A₁ * A₂) * X ^ 6 +
      C (b₁ * v + b₂ * u - a * c5 - t * c4) * X ^ 3 := by
    intro c d b₁ b₂ u v
    dsimp only [reduceOldH]
    rw [hprod_coeffs c d b₁ b₂ u v]
    have hcoeff5 :
        (X ^ 10 + C (c + d) * X ^ 9 + C (a + t * c + (a + t * d) + c * d) * X ^ 8 +
          C (b₁ + b₂ + c * (a + t * d) + d * (a + t * c)) * X ^ 7 +
          C (u + v + c * b₂ + d * b₁ + (a + t * c) * (a + t * d)) * X ^ 6 +
          C (c * v + d * u + (a + t * c) * b₂ + (a + t * d) * b₁) * X ^ 5 +
          C (b₁ * b₂ + (a + t * c) * v + (a + t * d) * u) * X ^ 4 +
          C (b₁ * v + b₂ * u) * X ^ 3 + C (u * v) * X ^ 2).coeff 5 =
        c * v + d * u + (a + t * c) * b₂ + (a + t * d) * b₁ := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have hcoeff4 :
        (X ^ 10 + C (c + d) * X ^ 9 + C (a + t * c + (a + t * d) + c * d) * X ^ 8 +
          C (b₁ + b₂ + c * (a + t * d) + d * (a + t * c)) * X ^ 7 +
          C (u + v + c * b₂ + d * b₁ + (a + t * c) * (a + t * d)) * X ^ 6 +
          C (c * v + d * u + (a + t * c) * b₂ + (a + t * d) * b₁) * X ^ 5 +
          C (b₁ * b₂ + (a + t * c) * v + (a + t * d) * u) * X ^ 4 +
          C (b₁ * v + b₂ * u) * X ^ 3 + C (u * v) * X ^ 2).coeff 4 =
        b₁ * b₂ + (a + t * c) * v + (a + t * d) * u := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have hcoeff2 :
        (X ^ 10 + C (c + d) * X ^ 9 + C (a + t * c + (a + t * d) + c * d) * X ^ 8 +
          C (b₁ + b₂ + c * (a + t * d) + d * (a + t * c)) * X ^ 7 +
          C (u + v + c * b₂ + d * b₁ + (a + t * c) * (a + t * d)) * X ^ 6 +
          C (c * v + d * u + (a + t * c) * b₂ + (a + t * d) * b₁) * X ^ 5 +
          C (b₁ * b₂ + (a + t * c) * v + (a + t * d) * u) * X ^ 4 +
          C (b₁ * v + b₂ * u) * X ^ 3 + C (u * v) * X ^ 2).coeff 2 = u * v := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    have hcoeff1 :
        (X ^ 10 + C (c + d) * X ^ 9 + C (a + t * c + (a + t * d) + c * d) * X ^ 8 +
          C (b₁ + b₂ + c * (a + t * d) + d * (a + t * c)) * X ^ 7 +
          C (u + v + c * b₂ + d * b₁ + (a + t * c) * (a + t * d)) * X ^ 6 +
          C (c * v + d * u + (a + t * c) * b₂ + (a + t * d) * b₁) * X ^ 5 +
          C (b₁ * b₂ + (a + t * c) * v + (a + t * d) * u) * X ^ 4 +
          C (b₁ * v + b₂ * u) * X ^ 3 + C (u * v) * X ^ 2).coeff 1 = 0 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    rw [hcoeff5, hcoeff4, hcoeff2, hcoeff1]
    dsimp only [Rpoly, Qpoly]
    simp only [map_zero, zero_mul, sub_zero, map_sub, map_add, map_mul]
    ring
  constructor
  · rintro ⟨c, d, b₁, b₂, u, v, heq⟩
    rw [hred_eq c d b₁ b₂ u v] at heq
    have heq9 : c + d = h9 := by
      have := congrArg (fun p : ℝ[X] => p.coeff 9) heq
      simp only [Hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linarith
    have heq8 : (a + t * c) + (a + t * d) + c * d = h8 := by
      have := congrArg (fun p : ℝ[X] => p.coeff 8) heq
      simp only [Hpoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
      norm_num at this
      linarith
    unfold Hdisc
    have hsq : Hdisc t a h9 h8 = (c - d) ^ 2 := by
      unfold Hdisc
      rw [← heq9, ← heq8]; ring
    unfold Hdisc at hsq
    rw [hsq]
    exact sq_nonneg (c - d)
  · intro hΔ
    let s := Real.sqrt (Hdisc t a h9 h8)
    have hs2 : s ^ 2 = Hdisc t a h9 h8 := Real.sq_sqrt hΔ
    let c := (h9 + s) / 2
    let d := (h9 - s) / 2
    let A₁ := a + t * c
    let A₂ := a + t * d
    let β := h7 - c * A₂ - d * A₁
    let b₁ := (β - 1 + (c - d) * (a + t ^ 2)) / 2
    let b₂ := β - b₁
    let cs := h6 - c * b₂ - d * b₁ - A₁ * A₂
    let val0 := b₁ * cs - a * (c * cs + A₁ * b₂ + A₂ * b₁) - t * (A₁ * cs + b₁ * b₂)
    let u := h3 - val0
    let v := cs - u
    refine ⟨c, d, b₁, b₂, u, v, ?_⟩
    rw [hred_eq c d b₁ b₂ u v]
    unfold Hpoly
    have h9eq : c + d = h9 := by dsimp [c, d]; ring
    have h8eq : A₁ + A₂ + c * d = h8 := by
      dsimp [A₁, A₂, c, d]
      have : (a + t * ((h9 + s) / 2)) + (a + t * ((h9 - s) / 2)) + ((h9 + s) / 2) * ((h9 - s) / 2) =
          h8 + (Hdisc t a h9 h8 - s ^ 2) / 4 := by
        unfold Hdisc; ring
      rw [this, hs2]; ring
    have h7eq : b₁ + b₂ + c * A₂ + d * A₁ = h7 := by dsimp [b₂, β]; ring
    have h6eq : u + v + c * b₂ + d * b₁ + A₁ * A₂ = h6 := by dsimp [v, cs]; ring
    have h3eq : b₁ * v + b₂ * u - a * (c * v + d * u + A₁ * b₂ + A₂ * b₁) -
        t * (b₁ * b₂ + A₁ * v + A₂ * u) = h3 := by
      dsimp [v, u, val0, b₂, b₁, A₁, A₂]
      ring
    rw [h9eq, h8eq, h7eq, h6eq, h3eq]

end

end Ch6Upper.Eight55
