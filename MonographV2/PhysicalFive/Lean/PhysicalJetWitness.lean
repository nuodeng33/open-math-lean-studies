import PhysicalJetRegular
import PhysicalJetMixed

/-! One direction in each of the sixteen cones suffices. Keep the seven
additional finite tests explicit at the interface to the matrix certificates. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open MF25.RayJet MF25.NILWitness Filter Topology Set
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
variable {z : Roots} {k : Site → Marks45.Chart} {J : Site → Active →L[ℝ] Marks45.Chart}
    {y : Center} {L : Fin 3 → Active →L[ℝ] ℝ} {W S : Params → Transition45.Shape}
    {b : Family Marks45.Chart} {u : Site → Set Marks45.Chart} {ρ : ℝ}
    {σ : Signs} {v : Transition45.Shape}

theorem RayInputs.witnessed (a : RayInputs z k J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ) :
    Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z)) := by
  apply g.signed.witnessed_from_cubic (jetSpeed z k J) a.separate ![-1,1,0,-1] a.generic
  intro σ v ch ok
  have reg (i) := a.regular_ray r g ok i
  have mix (j) (vis : included σ (mixed j)) := a.mixed_ray r g ch ok j vis
  refine ⟨?_,?_,fun j vis => (mix j vis).2.2⟩
  · rintro ⟨⟨i,d⟩,vis⟩
    cases i with
    | inl i =>
      change Unit at d
      cases d
      exact (reg i).1
    | inr i => exact (mix i vis).1 d
  apply eventually_all.mpr
  rintro ⟨⟨i,d⟩,vis⟩
  cases i with
  | inl i =>
    change Unit at d
    cases d
    exact (reg i).2
  | inr i => exact (mix i vis).2.1 d

#print axioms RayInputs.witnessed
end
end MF25.Crossing44.Reconstructed
