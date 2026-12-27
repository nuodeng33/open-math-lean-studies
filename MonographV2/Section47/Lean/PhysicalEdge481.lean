import FreeEdge481
import Ch4Geom.L018

/-! On the actual compact union each original free edge can be avoided by
a homotopy stationary on the entire degree-drop locus. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

def EscapedPlane (R : Mat33) : Prop :=
  ∃ Q : FlatActualUnionPoint, Q.val = R ∧
    Escapes {W : FlatActualUnionPoint | W.val ∈ DropLocusUnion} Q

theorem freeA (u : Fin 25 → ℝ) {p : E32}
    (hp : AlgebraicIndependent ℚ p) (hfix : matVec33 (normProj25 .square16 u) p = p) :
    EscapedPlane (aHalfProj u (aRawMean u) (aEdgeK u) 0) := by
  let v := aRawMean u
  let x := aHalfCoordCenter u v
  let d : ACompleteCoordComponents := (0,0,0,0,1,0)
  obtain ⟨r, hr, δ, hδ, P, ψ, V, hv, hopen, hP, hψ, hc, _, hl, hm, hi⟩ :=
    actualA_incident_half_chart u hp hfix
  have hx : P x ∈ V := by
    rw [hv]
    simp only [Set.mem_ofPred_eq]
    rw [hc]
    exact mem_ball_self hδ
  refine ⟨P x, hc, escape_half
    (isCompact_DropLocusUnion.isClosed.preimage continuous_subtypeVal)
    actualAHalfTau d x rfl rfl r hr P ψ V hopen hP hψ hl hm hi hx ?_⟩
  intro h
  have hbad : (P x).val ∈ Gr8Pi31 := h.2
  rw [hc] at hbad
  exact aHalfProj_not_drop u v (aEdgeK u) 0 hbad

theorem freeC (u : Fin 25 → ℝ) {p : E32}
    (hp : AlgebraicIndependent ℚ p) (hfix : matVec33 (normProj25 .product24 u) p = p) :
    EscapedPlane (cHalfProj u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u) 0) := by
  let v := cRawMean u
  let a := cRawFinalA u
  let b := cRawFinalB u
  let x := cHalfCoordCenter u v a b
  let d : CCompleteCoordComponents := (0,0,0,1,0,0,0)
  obtain ⟨r, hr, δ, hδ, P, ψ, V, hv, hopen, hP, hψ, hc, _, hl, hm, hi⟩ :=
    actualC_incident_half_chart u hp hfix
  have hx : P x ∈ V := by
    rw [hv]
    simp only [Set.mem_ofPred_eq]
    rw [hc]
    exact mem_ball_self hδ
  refine ⟨P x, hc, escape_half
    (isCompact_DropLocusUnion.isClosed.preimage continuous_subtypeVal)
    actualCHalfTau d x rfl rfl r hr P ψ V hopen hP hψ hl hm hi hx ?_⟩
  intro h
  have hbad : (P x).val ∈ Gr8Pi31 := h.2
  rw [hc] at hbad
  exact cHalfProj_not_drop u v cEdgeK a b 0 hbad

#print axioms EscapedPlane
#print axioms freeA
#print axioms freeC
end
end MultiplicationBudget.DropUnion.Twisted481
