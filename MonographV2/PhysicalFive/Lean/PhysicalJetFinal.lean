import PhysicalJetRows
import PhysicalJetWitness

/-! The three actual mixed null columns and the finite certificate
interface for the sixteen signed directions. -/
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

def jetKernel (z : Roots) : Site → Marks45.Chart
  | .inl _ => 0
  | .inr j => SevenActual.actualKernel z.x0 (finitePos z j)

theorem mixed_kernel (r : AtRoot z) (j : Fin 3) :
    sigmaCLM (jetKernel z (mixed j)) = 1 ∧
    piCLM (jetKernel z (mixed j)) = finitePos z j ∧
    fderiv ℝ (Marks45.model 0) (sites z (mixed j)) (jetKernel z (mixed j)) = 0 ∧
    fderiv ℝ (Marks45.shape 0) (sites z (mixed j)) (jetKernel z (mixed j)) = 0 := by
  have hv := finite_nonzero z j
  have hV : SevenActual.listed z.x0 (finitePos z j) := decoded_listed z r j.succ
  exact ⟨rfl,rfl,SevenActual.actualKernel_model r.hy r.hp hv hV,
    SevenActual.actualKernel_shape _ hv⟩

structure MatrixInputs (z : Roots) (J : Site → Active →L[ℝ] Marks45.Chart) : Prop where
  inv : ∀ i, Function.LeftInverse (J i)
    (aug (Marks45.model 0) (sites z i) (jetKernel z i) sigmaCLM)
  separate : Function.Injective (jetSpeed z (jetKernel z) J)
  contact : piCLM ∘L J contactSite ∘L kick ≠ 0
  fold : ∀ j, sigmaCLM ∘L J (mixed j) ∘L kick ≠ 0
  cubic : ∀ j, jetOdd z (jetKernel z) J j ≠ 0

theorem MatrixInputs.toRayInputs (a : MatrixInputs z J) (r : AtRoot z) :
    RayInputs z (jetKernel z) J := by
  exact ⟨fun _ => rfl,a.inv,fun j => (mixed_kernel r j).2.2.1,fun j => (mixed_kernel r j).2.2.2,
    fun _ => rfl,finite_nonzero z,a.separate,a.contact,a.fold,a.cubic⟩

theorem MatrixInputs.witnessed (a : MatrixInputs z J) (r : AtRoot z)
    (g : Germs y (actualW z) (sites z) L W b u S ρ) :
    Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z)) :=
  (a.toRayInputs r).witnessed r g

theorem original_of_matrices (r : AtRoot z) (h : DifferentialInputs y z L) (a : MatrixInputs z J) :
    ∃ (w : Cubic) (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      w = SevenActual.cubicTarget z.x0 ∧
      (∀ i, sites z i ∈ u i) ∧
      SevenData (Sys y) validChart (discMap sigmaCLM piCLM) ((0,along0 w),init4 w) (sites z) W b ∧
      SignedNeighborhood W S (0,along0 w) (init4 w) ρ
        (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧
      FirstOrdinaryScope y w W b u S ρ := by
  obtain ⟨W,b,u,S,ρ,g,hw,s⟩ := physical_first_of_centers_and_rays (h.at_centers r)
    (fun _ _ _ _ _ germ => a.witnessed r germ)
  exact ⟨_,W,b,u,S,ρ,rfl,fun i => (g.op i).2,g.data,g.signed,hw,s⟩

#print axioms mixed_kernel
#print axioms MatrixInputs.toRayInputs
#print axioms MatrixInputs.witnessed
#print axioms original_of_matrices
end
end MF25.Crossing44.Reconstructed
