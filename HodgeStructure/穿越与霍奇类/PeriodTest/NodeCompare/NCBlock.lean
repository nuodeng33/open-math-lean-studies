import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace NodeCompare

variable {A : Type} [Ring A]

abbrev Block (A : Type) := Matrix (Fin 2) (Fin 2) A

def D : Block A := !![0, 1; 0, 0]
def W (n T : A) : Block A := !![0, 0; n, T]
def upper (n T : A) : Block A := !![n, T; 0, n]
def diagSum (F : Block A) : A := F 0 0 + F 1 1

theorem block_mul (n T F J : A) :
    upper n T * upper F J = upper (n*F) (n*J+T*F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two]

theorem dw (n T : A) : D * W n T + W n T * D = upper n T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, W, upper]

theorem tr_one (n T F J : A) : diagSum (W n T * upper F J) = n*J+T*F := by
  simp [diagSum, W, upper]


def linProd (x y : A × A) : A × A :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

def dpow (F J : A) : ℕ → A
  | 0 => 0
  | k+1 => F^k * J + dpow F J k * F

theorem upper_pow (F J : A) (k : ℕ) :
    upper F J ^ k = upper (F^k) (dpow F J k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, dpow]
  | succ k h => rw [pow_succ, h, block_mul, dpow, pow_succ]

theorem diag_add (F G : Block A) : diagSum (F+G) = diagSum F + diagSum G := by
  simp only [diagSum, Matrix.add_apply]
  exact add_add_add_comm _ _ _ _

theorem diag_neg (F : Block A) : diagSum (-F) = -diagSum F := by
  simp [diagSum, add_comm]

theorem normal (n t : A) :
    linProd (D, upper n t) (1,-W n t) = linProd (1,W n t) (D,0) ∧
    linProd (D, -upper n t) (1,W n t) = linProd (1,-W n t) (D,0) := by
  simp [linProd, ← dw, add_comm]

theorem inverse (w : A) :
    linProd (1,w) (1,-w) = (1,0) ∧ linProd (1,-w) (1,w) = (1,0) := by
  simp [linProd]

theorem jump (w : A) :
    linProd (1,-w) (1,-w) = (1,-(w+w)) := by
  simp [linProd]

def coeff (n t F J : A) (k : ℕ) : A := n * dpow F J k + t * F^k

theorem reader (n t F J : A) (k : ℕ) :
    diagSum ((linProd (1,-W n t) (1,-W n t)).2 * (upper F J)^k) =
         -(coeff n t F J k + coeff n t F J k) := by
  rw [jump]
  change diagSum ((-(W n t + W n t)) * (upper F J)^k) = _
  rw [upper_pow, neg_mul, add_mul, diag_neg, diag_add, tr_one]
  rfl


def linPow (u : A × A) : ℕ → A × A
  | 0 => (1,0)
  | k+1 => linProd (linPow u k) u

theorem expand (F J : A) (k : ℕ) : linPow (F,J) k = (F^k, dpow F J k) := by
  induction k with
  | zero => simp [linPow, dpow]
  | succ k hk => rw [linPow, hk, dpow, pow_succ]; rfl

def reesData (n t F J : A) (k : ℕ) : Prop :=
  ∃ plus minus : Block A × Block A,
      linProd (D, upper n t) plus = linProd minus (D,0) ∧
      linProd (D,-upper n t) minus = linProd plus (D,0) ∧
      linProd minus plus = (1,0) ∧ linProd plus minus = (1,0) ∧
      diagSum ((linProd plus plus).2 * (upper F J)^k) =
          -((linProd (n,t) (linPow (F,J) k)).2 + (linProd (n,t) (linPow (F,J) k)).2)

theorem rees (n t F J : A) (k : ℕ) : reesData n t F J k := by
  refine ⟨(1,-W n t), (1,W n t), (normal n t).1, (normal n t).2,
    (inverse (W n t)).1, (inverse (W n t)).2, ?_⟩
  rw [reader, expand]
  rfl

end NodeCompare
