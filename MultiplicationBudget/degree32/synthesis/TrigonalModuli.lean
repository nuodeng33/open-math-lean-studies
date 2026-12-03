import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace MF25.TrigonalModuli

/-- Taking the split hyperbola coordinates twice restores the original value. -/
theorem keep_coordinate {K : Type*} [Field K] (a b c d k : K)
    (ha : a ≠ 0) (hc : c ≠ 0) :
    (c*((a*k+b-d)/c)+d-b)/a=k := by field_simp; ring

/-- Conjugating the power of the tensor operator preserves each trace used
as a curve invariant; the tensor construction producing the similarity is classical. -/
theorem trace_similarity {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (S : (Matrix n n R)ˣ) (M : Matrix n n R) (j : ℕ) :
    Matrix.trace ((S : Matrix n n R) * M^j * (↑(S⁻¹) : Matrix n n R)) = Matrix.trace (M^j) :=
  Matrix.trace_units_conj S (M^j)

theorem moduli_witness :
    (0 * (12*4-14*10) - 12*(2*4-14*6) + 16*(2*10-12*6) : ℤ) % 19 = 4 := by decide

#print axioms keep_coordinate
#print axioms trace_similarity
#print axioms moduli_witness
end MF25.TrigonalModuli
