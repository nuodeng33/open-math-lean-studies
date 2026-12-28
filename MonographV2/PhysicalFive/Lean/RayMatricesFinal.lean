import RayMatricesSpecial
import RayMatricesRank

/-! Assembly of the real inverse family and all finite separation conditions
from exact reductions at a single place. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open MF25.Crossing44.Reconstructed MF25.RayJet Transition45 BoxCheck.Four
open scoped Matrix

variable {z : Roots} {B C : Matrices39} {d : Site → Fin 39 → K}
    {p : Fin 3 → Fin 39 → K} {q : Fin 3 → K}
    {V : RealMatrices39}

theorem FRed.separates {x y : ℝ} {a b : K} (hx : FRed x a) (hy : FRed y b) (ne : a ≠ b) :
    x ≠ y := sub_ne_zero.mp ((hx.sub hy).nonzero (sub_ne_zero.mpr ne))

theorem Transfer421.velocity (h : Transfer421 z B C d p q)
    (v : ∀ i r s, FRed (V i r s) (C i r s)) (i : Site) :
    FRed (jetSpeed z (jetKernel z) (inverseFamily V) i (Pi.single 0 1) 0)
      (dotProduct (d i) (fun r => C i r 0)) := by
  change FRed (flatShape z i (chartInverse (V i) (kick (Pi.single 0 1))) 0) _
  rw [kick_column]
  exact red_observer_column (D:=flatShape z i) (i:=0) (v i) (h.shape i) 0

theorem Transfer421.odd_piece (h : Transfer421 z B C d p q)
    (v : ∀ i r s, FRed (V i r s) (C i r s)) (j : Fin 3) :
    FRed (jetOdd z (jetKernel z) (inverseFamily V) j (Pi.single 0 1) 0)
      (q j - dotProduct (d (mixed j)) ((C (mixed j)).mulVec (p j))) := by
  let i := mixed j
  let y := chartInverse (V i) (kick (Pi.single 0 1))
  have hy : RInput y (unflattenK (fun r => C i r 0)) := by
    unfold y
    rw [kick_column]
    exact red_inverse_column (v i) 0
  have a := h.cubic_shape j y hy
  have b := h.cubic_model j y hy
  change FRed (cubicShape z j y 0 -
    flatShape z i (chartInverse (V i) (cubicModel z j y)) 0) _
  exact a.sub (red_observer_vector (D:=flatShape z i) (i:=0) (v i) (h.shape i) b)

theorem Transfer421.crossing (h : Transfer421 z B C d p q) (hc : Certificate421 B C d p q) :
    ∃ J, CrossingMatrices z J := by
  have e (i) := real_inverse_exists (A:=chartMatrix (flatModel z i)) (B:=B i) (C:=C i)
    (h.model i) (hc.right i)
  choose V ha v using e
  refine ⟨inverseFamily V,fun i => red_chart_inverse (ha i),rank_transfer v hc.rank,?_,?_⟩
  · intro i j eq
    by_contra ne
    have sep := (h.velocity v i).separates (h.velocity v j) (hc.separate.ne ne)
    exact sep (congrArg (fun A : Transition45.Shape →L[ℝ] Transition45.Shape =>
      A (Pi.single 0 1) 0) eq)
  intro j eq
  have nz := (h.odd_piece v j).nonzero (sub_ne_zero.mpr (hc.cubic j))
  rw [eq] at nz
  exact nz rfl

theorem Reduced.crossing {k : K} {u : Fin 3 → K} (h : Reduced z k u)
    (hc : Certificate421 (model421 k u) C (observer421 k u)
      (cubeModel421 k u C) (cubeShape421 k u C)) :
    ∃ J, CrossingMatrices z J := (h.transfer C).crossing hc

#print axioms Transfer421.velocity
#print axioms Transfer421.odd_piece
#print axioms Transfer421.crossing
#print axioms Reduced.crossing
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
