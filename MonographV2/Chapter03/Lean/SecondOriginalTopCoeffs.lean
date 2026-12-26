import BRowScheme
import Mathlib.Algebra.Polynomial.Reverse

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 670000
variable {R : Type} [CommRing R]

theorem coeff_mul_top_two {P Q : R[X]} {m n : ℕ}
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (P*Q).coeff (m+n-2) =
      P.coeff m * Q.coeff (n-2) +
      P.coeff (m-1) * Q.coeff (n-1) +
      P.coeff (m-2) * Q.coeff n := by
  rw [←revAt_le (by omega : 2 ≤ m+n),←coeff_reflect,reflect_mul P Q hp hq,coeff_mul,
    show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide +kernel]
  norm_num [Finset.sum_insert,coeff_reflect,revAt_le (by omega : 0 ≤ m),
    revAt_le (by omega : 1 ≤ m),
    revAt_le (by omega : 2 ≤ m),
    revAt_le (by omega : 0 ≤ n),
    revAt_le (by omega : 1 ≤ n),
    revAt_le (by omega : 2 ≤ n)]
  ring

theorem coeff_mul_top_three {P Q : R[X]} {m n : ℕ}
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (P*Q).coeff (m+n-3) =
      P.coeff m * Q.coeff (n-3) +
      P.coeff (m-1) * Q.coeff (n-2) +
      P.coeff (m-2) * Q.coeff (n-1) +
      P.coeff (m-3) * Q.coeff n := by
  rw [←revAt_le (by omega : 3 ≤ m+n),←coeff_reflect,reflect_mul P Q hp hq,coeff_mul,
    show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide +kernel]
  norm_num [Finset.sum_insert,coeff_reflect,revAt_le (by omega : 0 ≤ m),
    revAt_le (by omega : 1 ≤ m),
    revAt_le (by omega : 2 ≤ m),
    revAt_le (by omega : 3 ≤ m),
    revAt_le (by omega : 0 ≤ n),
    revAt_le (by omega : 1 ≤ n),
    revAt_le (by omega : 2 ≤ n),
    revAt_le (by omega : 3 ≤ n)]
  ring

theorem coeff_mul_top_four {P Q : R[X]} {m n : ℕ}
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (P*Q).coeff (m+n-4) =
      P.coeff m * Q.coeff (n-4) +
      P.coeff (m-1) * Q.coeff (n-3) +
      P.coeff (m-2) * Q.coeff (n-2) +
      P.coeff (m-3) * Q.coeff (n-1) +
      P.coeff (m-4) * Q.coeff n := by
  rw [←revAt_le (by omega : 4 ≤ m+n),←coeff_reflect,reflect_mul P Q hp hq,coeff_mul,
    show Finset.antidiagonal 4={(0,4),(1,3),(2,2),(3,1),(4,0)} by decide +kernel]
  norm_num [Finset.sum_insert,coeff_reflect,revAt_le (by omega : 0 ≤ m),
    revAt_le (by omega : 1 ≤ m),
    revAt_le (by omega : 2 ≤ m),
    revAt_le (by omega : 3 ≤ m),
    revAt_le (by omega : 4 ≤ m),
    revAt_le (by omega : 0 ≤ n),
    revAt_le (by omega : 1 ≤ n),
    revAt_le (by omega : 2 ≤ n),
    revAt_le (by omega : 3 ≤ n),
    revAt_le (by omega : 4 ≤ n)]
  ring

theorem coeff_mul_top_five {P Q : R[X]} {m n : ℕ}
    (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) (hm : 5 ≤ m) (hn : 5 ≤ n) :
    (P*Q).coeff (m+n-5) =
      P.coeff m * Q.coeff (n-5) +
      P.coeff (m-1) * Q.coeff (n-4) +
      P.coeff (m-2) * Q.coeff (n-3) +
      P.coeff (m-3) * Q.coeff (n-2) +
      P.coeff (m-4) * Q.coeff (n-1) +
      P.coeff (m-5) * Q.coeff n := by
  rw [←revAt_le (by omega : 5 ≤ m+n),←coeff_reflect,reflect_mul P Q hp hq,coeff_mul,
    show Finset.antidiagonal 5={(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)} by decide +kernel]
  norm_num [Finset.sum_insert,coeff_reflect,revAt_le (by omega : 0 ≤ m),
    revAt_le (by omega : 1 ≤ m),
    revAt_le (by omega : 2 ≤ m),
    revAt_le (by omega : 3 ≤ m),
    revAt_le (by omega : 4 ≤ m),
    revAt_le (by omega : 5 ≤ m),
    revAt_le (by omega : 0 ≤ n),
    revAt_le (by omega : 1 ≤ n),
    revAt_le (by omega : 2 ≤ n),
    revAt_le (by omega : 3 ≤ n),
    revAt_le (by omega : 4 ≤ n),
    revAt_le (by omega : 5 ≤ n)]
  ring

#print axioms coeff_mul_top_two
#print axioms coeff_mul_top_three
#print axioms coeff_mul_top_five
end
end MultiplicationBudget.BRowBridge
