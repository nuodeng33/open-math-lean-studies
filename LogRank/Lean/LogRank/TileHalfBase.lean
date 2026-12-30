module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The Euclidean volume of a finite list, including the empty list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mass (x : Fin n → E) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.of fun i j => inner ℝ (x i) (x j)))

theorem mass_pos {x : Fin n → E} (hx : LinearIndependent ℝ x) : 0 < mass x :=
  Real.sqrt_pos_of_pos (Matrix.posDef_gram_of_linearIndependent hx).det_pos

theorem mass_nonneg (x : Fin n → E) : 0 ≤ mass x := Real.sqrt_nonneg _

theorem independent_of_mass_pos {x : Fin n → E} (hx : 0 < mass x) :
    LinearIndependent ℝ x :=
  Matrix.linearIndependent_of_det_gram_ne_zero (Real.sqrt_pos.mp hx).ne'

end LogRank.Tile
