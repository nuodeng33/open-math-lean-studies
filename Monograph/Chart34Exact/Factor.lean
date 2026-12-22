module

public import Extensions.Chart34

/-! The fixed evaluation grid and the sign of a single row transposition. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


abbrev Mod := ZMod 101
abbrev M33 (R : Type*) := Matrix (Fin 33) (Fin 33) R

def evaluationGrid (R : Type*) [CommRing R] : M33 R :=
  Matrix.vandermonde (fun i => (i.val:R))

def swap : Equiv.Perm (Fin 33) := Equiv.swap 0 32

theorem swapped_factor (A L U : M33 Mod) (hl : L.IsLowerTriangular)
    (hu : U.IsUpperTriangular) (he : L*U=A.submatrix swap id) :
    A.det = -((∏ i, L i i)*(∏ i, U i i)) := by
  rw [← Matrix.det_of_isLowerTriangular L hl, ← Matrix.det_of_isUpperTriangular hu,
    ← Matrix.det_mul, he, Matrix.det_permute, swap, Equiv.Perm.sign_swap (by decide)]
  simp

set_option maxRecDepth 90000 in
set_option maxHeartbeats 12000000 in
theorem grid_residue : (evaluationGrid Mod).det=87 := by
  rw [evaluationGrid, Matrix.det_vandermonde]
  decide +kernel

end MultiplicationBudget.Chart.Exact34
