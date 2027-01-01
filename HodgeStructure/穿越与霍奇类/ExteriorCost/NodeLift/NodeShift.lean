import NodeMove
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix
namespace NodeLift

variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

theorem det_move (e : R) (he : e*e = 0) (X H : Matrix ι ι R) (s : Finset ι) :
    (move e X H s).det = X.det + e * ∑ j ∈ s, (X.adjugate * H) j j := by
  induction s using Finset.induction_on with
  | empty =>
    have : move e X H ∅ = X := by ext; simp [move]
    simp [this]
  | @insert j s hj ih =>
    rw [move_insert, det_updateCol_add, det_updateCol_smul, move_same _ _ _ _ _ hj,
        scale_step e he, ih, Finset.sum_insert hj]
    ring

theorem det_shift (e : R) (he : e*e = 0) (X H : Matrix ι ι R) :
    (X+e • H).det = X.det+e * (X.adjugate * H).trace := by
  have h : move e X H Finset.univ = X+e • H := by ext; simp [move]
  rw [← h, det_move e he, trace]
  rfl

end NodeLift
