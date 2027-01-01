import NodeSlantModel
import Mathlib.Algebra.Polynomial.Roots

namespace NodeSlant
noncomputable section
open Polynomial Function

variable {r g : ℕ}

abbrev PolyTensor (g r : ℕ) := Word g r → ℚ[X]

def pRow (p : PolyTensor g r) (a : Fin r) (i j : Fin g) (w : Word g r) : ℚ[X] :=
  if w a = e i then p (update w a (f j)) else 0

def pRaise (p : PolyTensor g r) (i j : Fin g) (w : Word g r) : ℚ[X] :=
  (∑ a, pRow p a i j w) + ∑ a, pRow p a j i w

def evalAt (p : PolyTensor g r) (t : ℚ) (w : Word g r) : ℚ :=
  (p w).eval t

def termAt (p : PolyTensor g r) (k : ℕ) (w : Word g r) : ℚ :=
  (p w).coeff k

def Bound (p : PolyTensor g r) (d : ℕ) : Prop := ∀ w, (p w).natDegree ≤ d

theorem pRow_bound (p : PolyTensor g r) {d : ℕ} (h : Bound p d)
    (a : Fin r) (i j : Fin g) (w : Word g r) : (pRow p a i j w).natDegree ≤ d := by
  unfold pRow
  split
  · exact h _
  · simp

theorem pRaise_bound (p : PolyTensor g r) {d : ℕ} (h : Bound p d)
    (i j : Fin g) : Bound (pRaise p i j) d := by
  intro w
  apply natDegree_add_le_of_degree_le <;> exact natDegree_sum_le_of_forall_le _ _
    (fun a _ => pRow_bound p h a _ _ w)

theorem pRaise_eval (p : PolyTensor g r) (i j : Fin g) (t : ℚ) :
    evalAt (pRaise p i j) t = raiseSym (evalAt p t) i j := by
  funext w
  simp [pRaise, raiseSym, raiseOne, evalAt, pRow, row, eval_finsetSum, apply_ite]

theorem pRaise_term (p : PolyTensor g r) (i j : Fin g) (k : ℕ) :
    termAt (pRaise p i j) k = raiseSym (termAt p k) i j := by
  funext w
  simp [pRaise, raiseSym, raiseOne, termAt, pRow, row, apply_ite, ite_apply]


def pTest (p : PolyTensor g r) (is : List (Fin g × Fin g)) : PolyTensor g r :=
  is.foldl (fun y a => pRaise y a.1 a.2) p

theorem pTest_bound (p : PolyTensor g r) {d : ℕ} (h : Bound p d)
    (is : List (Fin g × Fin g)) : Bound (pTest p is) d := by
  induction is generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih _ (pRaise_bound p h _ _)

theorem pTest_eval (p : PolyTensor g r) (is : List (Fin g × Fin g)) (t : ℚ) :
    evalAt (pTest p is) t = test (evalAt p t) is := by
  induction is generalizing p with
  | nil => rfl
  | cons a is ih =>
    change evalAt (pTest (pRaise p a.1 a.2) is) t = _
    rw [ih, pRaise_eval]
    rfl

theorem pTest_term (p : PolyTensor g r) (is : List (Fin g × Fin g)) (k : ℕ) :
    termAt (pTest p is) k = test (termAt p k) is := by
  induction is generalizing p with
  | nil => rfl
  | cons a is ih =>
    change termAt (pTest (pRaise p a.1 a.2) is) k = _
    rw [ih, pRaise_term]
    rfl

end
end NodeSlant
