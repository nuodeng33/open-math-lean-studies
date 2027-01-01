import NodeSlantPoly

namespace NodeSlant
noncomputable section

open Polynomial Function

variable {g r : ℕ}

def layers (x : Tensor g r) (i j : Fin g) : List (Fin r) → PolyTensor g r
  | [] => fun w => C (x w)
  | a :: as => fun w =>
    let p := layers x i j as
    p w + X * (pRow p a i j w + pRow p a j i w)

theorem layers_bound (x : Tensor g r) (i j : Fin g) (as : List (Fin r)) :
    Bound (layers x i j as) as.length := by
  induction as with
  | nil => intro w; simp [layers]
  | cons a as ih =>
    intro w
    rw [List.length_cons, layers]
    apply natDegree_add_le_of_degree_le
    · exact (ih w).trans (Nat.le_succ _)
    · apply natDegree_mul_le.trans
      rw [natDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right (natDegree_add_le_of_degree_le
        (pRow_bound _ ih a i j w) (pRow_bound _ ih a j i w)) _

theorem term_zero (x : Tensor g r) (i j : Fin g) (as : List (Fin r))
    (w : Word g r) : (layers x i j as w).coeff 0 = x w := by
  induction as with
  | nil => simp [layers]
  | cons a as ih => simp [layers, ih]

theorem term_one (x : Tensor g r) (i j : Fin g) (as : List (Fin r))
    (w : Word g r) :
    (layers x i j as w).coeff 1 = (as.map (fun a => row x a i j w + row x a j i w)).sum := by
  induction as with
  | nil => simp [layers]
  | cons a as ih =>
    rw [layers, coeff_add, coeff_X_mul, coeff_add, ih]
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 2 <;> unfold pRow row <;> split <;> simp [term_zero]


def shear (x : Tensor g r) (i j : Fin g) : PolyTensor g r :=
  layers x i j (List.ofFn id)

theorem shear_bound (x : Tensor g r) (i j : Fin g) : Bound (shear x i j) r := by
  simpa only [shear, List.length_ofFn] using layers_bound x i j (List.ofFn id)

theorem shear_term (x : Tensor g r) (i j : Fin g) :
    termAt (shear x i j) 1 = raiseSym x i j := by
  funext w
  simp [shear, termAt, term_one, List.map_ofFn, List.sum_ofFn, raiseSym, raiseOne,
    Finset.sum_add_distrib]

end
end NodeSlant
