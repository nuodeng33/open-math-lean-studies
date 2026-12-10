import MAISSymmetricElimination

/-!
Run from the Formal project with `lake env lean ../MAIS-O45/verify_hermite.lean`.
The guards execute the verified matrix elimination on exact rationals.
-/

open MAIS.SymmetricElimination

#guard matrixSignature (!![0, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℚ) == 0
#guard matrixSignature (!![0, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℚ) == -1
#guard matrixSignature (!![1 / 2, 3; 3, 2] : Matrix (Fin 2) (Fin 2) ℚ) == 0
#guard matrixSignature (0 : Matrix (Fin 3) (Fin 3) ℚ) == 0
