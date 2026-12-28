import PhysicalJetEquivalence
import RayMatricesResult
import SevenColumnAll
import Signals421Odd

/-! All sign cones, reciprocal positions and the column formula for
the same physical matrices, with no matrix or ray hypotheses. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open MF25.RayJet MF25.NILWitness Filter Topology Set
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

open SevenPlace

theorem physical_marked_rays (z : Roots) (r : AtRoot z) (y : Center) :
    let w := actualW z
    ∃ (J : Site → Active →L[ℝ] Marks45.Chart)
      (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      CrossingMatrices z J ∧ Germs y w (sites z) (jetNormals J) W b u S ρ ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧
      FirstOrdinaryScope y w W b u S ρ ∧
      (∀ j : Fin 3,
                    let x := sites z (mixed j)
                    let b₀ := jetKernel z (mixed j)
                    ∃ U : Active →L[ℝ] Marks45.Chart,
                      Function.LeftInverse U (column (Marks45.model 0) x b₀ sigmaUnit sigmaCLM) ∧
                      (∀ v, sigmaCLM (U v) = sigmaCLM (J (mixed j) v)) ∧
                      ∀ v, column (Marks45.shape 0) x b₀ sigmaUnit sigmaCLM (U v) =
                        aug (Marks45.shape 0) x b₀ sigmaCLM (J (mixed j) v)) ∧
      ∀ pattern : Signs, ∃ v : Transition45.Shape,
        chamber pattern (signedD W (0,along0 w) (init4 w) v) ∧
        jetGood z (jetKernel z) J v ∧
        (∀ i j, i ≠ j → jetSpeed z (jetKernel z) J i v ≠ jetSpeed z (jetKernel z) J j v) ∧
        ∀ j : Fin 3, included pattern (mixed j) →
          let q := inputRay w v
          let B := fun (i : Bool) t => b (mixed j) i (q t)
          ∃ m : Marks45.Chart → ℝ, ∃ c : ℝ, c ≠ 0 ∧
            (m = Marks45.plus ∨ m = Marks45.minus) ∧
            (∀ i, Tendsto (fun t => m (B i t)) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
            (∀ i, Tendsto (fun t => t⁻¹ * m (B i (t^2))) (𝓝[>] (0:ℝ)) (𝓝 (if i then c else -c))) ∧
            (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), Marks45.root (B i t) (m (B i t)) ∧ m (B i t) ≠ 0) ∧
            ∀ᶠ t in 𝓝[>] (0:ℝ), m (B false t) ≠ m (B true t) := by
  obtain ⟨_,_,V,_,_,_,m⟩ := matrices_from_rows all_local_rows r
  have h := m.inputs.differentials r y m.rank
  obtain ⟨W,b,u,S,ρ,g,hw,s⟩ := physical_first_of_centers_and_rays (h.at_centers r)
    (fun _ _ _ _ _ germ => m.inputs.witnessed r germ)
  exact ⟨inverseFamily V,W,b,u,S,ρ,m,g,hw,s,m.column_formula r,m.marked_rays r g⟩

#print axioms physical_marked_rays
end
end MF25.Crossing44.Reconstructed
