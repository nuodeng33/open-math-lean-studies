import ShiftLabel.Generic

namespace MultiplicationBudget.Ch3Shift
open Polynomial
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

variable {R S : Type*} [CommRing R] [CommRing S]

def det (w : Fin 38 → R) : R := w 1 * w 4 - w 0 * w 5
def line (w : Fin 38 → R) : R[X] := C (w 2) + X * C (w 3)

def q30 (w : Fin 38 → R) : R[X] :=
    C (det w) ^ 2 * C (w 6) +
    C (det w) ^ 2 * X * C (w 8) +
    C (det w) ^ 2 * X ^ 2 * C (w 10) +
    (-C (w 1) * line w) * C (det w) * C (w 12) +
    (C (w 0) * line w) * C (det w) * C (w 14)

def q31 (w : Fin 38 → R) : R[X] :=
    C (det w) ^ 2 * C (w 7) +
    C (det w) ^ 2 * X * C (w 9) +
    C (det w) ^ 2 * X ^ 2 * C (w 11) +
    (-C (w 1) * line w) * C (det w) * C (w 13) +
    (C (w 0) * line w) * C (det w) * C (w 15)

def q70 (w : Fin 38 → R) : R[X] :=
    C (det w) ^ 2 * C (w 16) +
    C (det w) ^ 2 * X * C (w 18) +
    C (det w) ^ 2 * X ^ 2 * C (w 20) +
    C (det w) ^ 2 * X ^ 3 * C (w 22) +
    C (det w) ^ 2 * X ^ 4 * C (w 24) +
    (-C (w 1) * line w) * C (det w) * C (w 25) +
    (-C (w 1) * line w) * C (det w) * X * C (w 27) +
    (-C (w 1) * line w) * C (det w) * X ^ 2 * C (w 29) +
    (-C (w 1) * line w) ^ 2 * C (w 30) +
    (C (w 0) * line w) * C (det w) * C (w 31) +
    (C (w 0) * line w) * C (det w) * X * C (w 33) +
    (C (w 0) * line w) * C (det w) * X ^ 2 * C (w 35) +
    (C (w 0) * line w) * (-C (w 1) * line w) * C (w 36) +
    (C (w 0) * line w) ^ 2 * C (w 37)

def q71 (w : Fin 38 → R) : R[X] :=
    C (det w) ^ 2 * C (w 17) +
    C (det w) ^ 2 * X * C (w 19) +
    C (det w) ^ 2 * X ^ 2 * C (w 21) +
    C (det w) ^ 2 * X ^ 3 * C (w 23) +
    (-C (w 1) * line w) * C (det w) * C (w 26) +
    (-C (w 1) * line w) * C (det w) * X * C (w 28) +
    (C (w 0) * line w) * C (det w) * C (w 32) +
    (C (w 0) * line w) * C (det w) * X * C (w 34)

def cross (w : Fin 38 → R) : R[X] := q70 w * q31 w - q30 w * q71 w

theorem cross_map (φ : R →+* S) (w : Fin 38 → R) :
    (cross w).map φ = cross (φ ∘ w) := by
  simp only [cross, q70, q71, q30, q31, line, det, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, map_C, map_X, Function.comp_apply,
    map_sub, map_mul]

theorem cross_bound (w : Fin 38 → R) : (cross w).natDegree ≤ 6 := by
  unfold cross q70 q71 q30 q31 line
  compute_degree!

theorem scaled_solution (w : Fin 38 → R) (a l t : R)
    (h0 : l * w 0 + a * w 1 = 0)
    (h10 : w 2 + t * w 3 + l * w 4 + a * w 5 = 0) :
    w 0 * (line w).eval t = det w * a ∧ -(w 1) * (line w).eval t = det w * l := by
  simp only [line,det,eval_add,eval_C,eval_mul,eval_X]
  constructor
  · linear_combination w 0 * h10 - w 4 * h0
  · linear_combination w 5 * h0 - w 1 * h10

theorem scaled3 (w : Fin 38 → R) (a l t u : R)
    (ha : w 0 * (line w).eval t = det w * a)
    (hl : -(w 1) * (line w).eval t = det w * l) :
    (q30 w).eval t + u * (q31 w).eval t = (det w)^2 *
      (w 6 +
      u * w 7 +
      t * w 8 +
      t * u * w 9 +
      t ^ 2 * w 10 +
      t ^ 2 * u * w 11 +
      l * w 12 +
      l * u * w 13 +
      a * w 14 +
      a * u * w 15) := by
  simp only [q30,q31,eval_add,eval_C,eval_mul,eval_X,eval_pow,eval_neg,ha,hl]
  ring

theorem scaled7 (w : Fin 38 → R) (a l t u : R)
    (ha : w 0 * (line w).eval t = det w * a)
    (hl : -(w 1) * (line w).eval t = det w * l) :
    (q70 w).eval t + u * (q71 w).eval t = (det w)^2 *
      (w 16 +
      u * w 17 +
      t * w 18 +
      t * u * w 19 +
      t ^ 2 * w 20 +
      t ^ 2 * u * w 21 +
      t ^ 3 * w 22 +
      t ^ 3 * u * w 23 +
      t ^ 4 * w 24 +
      l * w 25 +
      l * u * w 26 +
      l * t * w 27 +
      l * t * u * w 28 +
      l * t ^ 2 * w 29 +
      l ^ 2 * w 30 +
      a * w 31 +
      a * u * w 32 +
      a * t * w 33 +
      a * t * u * w 34 +
      a * t ^ 2 * w 35 +
      a * l * w 36 +
      a ^ 2 * w 37) := by
  simp only [q70,q71,eval_add,eval_C,eval_mul,eval_X,eval_pow,eval_neg,ha,hl]
  ring

/-- Determinant clearing and the cross product use no divisions. -/
theorem cross_vanishes (w : Fin 38 → R) (a l t u : R)
    (h0 : l * w 0 + a * w 1 = 0)
    (h10 : w 2 + t * w 3 + l * w 4 + a * w 5 = 0)
    (h3 : w 6 +
      u * w 7 +
      t * w 8 +
      t * u * w 9 +
      t ^ 2 * w 10 +
      t ^ 2 * u * w 11 +
      l * w 12 +
      l * u * w 13 +
      a * w 14 +
      a * u * w 15 = 0)
    (h7 : w 16 +
      u * w 17 +
      t * w 18 +
      t * u * w 19 +
      t ^ 2 * w 20 +
      t ^ 2 * u * w 21 +
      t ^ 3 * w 22 +
      t ^ 3 * u * w 23 +
      t ^ 4 * w 24 +
      l * w 25 +
      l * u * w 26 +
      l * t * w 27 +
      l * t * u * w 28 +
      l * t ^ 2 * w 29 +
      l ^ 2 * w 30 +
      a * w 31 +
      a * u * w 32 +
      a * t * w 33 +
      a * t * u * w 34 +
      a * t ^ 2 * w 35 +
      a * l * w 36 +
      a ^ 2 * w 37 = 0) : (cross w).eval t = 0 := by
  obtain ⟨ha,hl⟩ := scaled_solution w a l t h0 h10
  have h := scaled3 w a l t u ha hl
  have q := scaled7 w a l t u ha hl
  rw [h3,mul_zero] at h
  rw [h7,mul_zero] at q
  rw [cross,eval_sub,eval_mul,eval_mul]
  linear_combination (q31 w).eval t * q - (q71 w).eval t * h

#print axioms cross_map
#print axioms cross_bound
#print axioms cross_vanishes

end
end MultiplicationBudget.Ch3Shift
