module

public import MatrixCertificates.MultiplicationClassifyTree

@[expose] public section

namespace MultiplicationBudget.Classify32
open Polynomial Symbolic HighStrip
noncomputable section

def octicBasis : Basis (Fin 4) :=
  [H (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3),
   G (MvPolynomial.X 0),Polynomial.X^2,Polynomial.X]

theorem spec_octic (u : Fin 4 → ℝ) : spec u octicBasis =
    [H (u 0) (u 1) (u 2) (u 3),G (u 0),Polynomial.X^2,Polynomial.X] := by
  simp [spec,octicBasis,H,G]

end
end MultiplicationBudget.Classify32
