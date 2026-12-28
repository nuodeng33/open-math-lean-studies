import PhysicalJetPositions
import PhysicalJetCertified
import RayColumnComparison

/-! The explicit column replacement in the book agrees with the corrected
map used in the proof. The good straight rays also distinguish the marks
near reciprocal zero, with nonzero opposite velocities in the square parameter. -/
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

def sigmaUnit : Marks45.Chart := (0,0,0,1,0)

theorem CrossingMatrices.column_formula (m : CrossingMatrices z J) (r : AtRoot z) (j : Fin 3) :
    let x := sites z (mixed j)
    let K := jetKernel z (mixed j)
    ∃ U : Active →L[ℝ] Marks45.Chart,
      Function.LeftInverse U (column (Marks45.model 0) x K sigmaUnit sigmaCLM) ∧
      (∀ v, sigmaCLM (U v) = sigmaCLM (J (mixed j) v)) ∧
      ∀ v, column (Marks45.shape 0) x K sigmaUnit sigmaCLM (U v) =
        aug (Marks45.shape 0) x K sigmaCLM (J (mixed j) v) := by
  have h := mixed_kernel r j
  exact ⟨_,column_comparison h.2.2.1 h.2.2.2 h.1 (show sigmaCLM sigmaUnit = 1 from rfl)
    (m.inv (mixed j))⟩

theorem CrossingMatrices.marked_rays (m : CrossingMatrices z J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ) (pattern : Signs) :
    ∃ v : Transition45.Shape,
      chamber pattern (signedD W (0,along0 (actualW z)) (init4 (actualW z)) v) ∧
      jetGood z (jetKernel z) J v ∧
      (∀ i j, i ≠ j → jetSpeed z (jetKernel z) J i v ≠ jetSpeed z (jetKernel z) J j v) ∧
      ∀ j : Fin 3, included pattern (mixed j) →
        let q := inputRay (actualW z) v
        let B := fun (i : Bool) t => b (mixed j) i (q t)
        ∃ m : Marks45.Chart → ℝ, ∃ c : ℝ, c ≠ 0 ∧
          (m = Marks45.plus ∨ m = Marks45.minus) ∧
          (∀ i, Tendsto (fun t => m (B i t)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
          (∀ i, Tendsto (fun t => t⁻¹ * m (B i (t^2))) (𝓝[>] (0:ℝ)) (𝓝 (if i then c else -c))) ∧
          (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), Marks45.root (B i t) (m (B i t)) ∧ m (B i t) ≠ 0) ∧
          ∀ᶠ t in 𝓝[>] (0:ℝ), m (B false t) ≠ m (B true t) := by
  have a := m.inputs.toRayInputs r
  obtain ⟨v,ch,ok,ds⟩ := good_velocity_direction g.signed.chart.regular _ m.separate
    a.generic pattern
  exact ⟨v,ch,ok,ds,fun j vis => m.inputs.position_separation r g ch ok j vis⟩

#print axioms CrossingMatrices.column_formula
#print axioms CrossingMatrices.marked_rays
end
end MF25.Crossing44.Reconstructed
