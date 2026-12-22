module

public import MatrixCertificates.Degree32RankWitness

/-! Accounting for the row swap and for the evaluation Vandermonde. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors
open Chart Polynomial
open scoped Matrix

abbrev F := ZMod 101
abbrev M := Matrix (Fin 33) (Fin 33) F

def swapRows : Equiv.Perm (Fin 33) := Equiv.swap 0 32

lemma factor_det (A L U : M) (hl : L.IsLowerTriangular) (hu : U.IsUpperTriangular)
    (he : L * U = A.submatrix swapRows id) :
    A.det = -((∏ i, L i i) * (∏ i, U i i)) := by
  rw [← Matrix.det_of_isLowerTriangular L hl,← Matrix.det_of_isUpperTriangular hu,
    ← Matrix.det_mul,he,Matrix.det_permute,swapRows,Equiv.Perm.sign_swap (by decide)]
  simp

def samplesGrid (R : Type*) [CommRing R] : Matrix (Fin 33) (Fin 33) R :=
  Matrix.vandermonde fun i => (i.val:R)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 12000000 in
theorem grid_determinant : (samplesGrid F).det = 87 := by
  rw [samplesGrid,Matrix.det_vandermonde]
  decide +kernel

end MultiplicationBudget.Rank32.Minors
