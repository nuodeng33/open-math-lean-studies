import PhysicalJetTests

/-! A single finite interface for the simultaneous four-wall calculation. -/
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

def normalRow (J : Site → Active →L[ℝ] Marks45.Chart) (i : Fin 4) :
    Transition45.Shape →L[ℝ] ℝ :=
  Fin.cases (piCLM ∘L J contactSite ∘L kick)
    (fun j => sigmaCLM ∘L J (mixed j) ∘L kick) i

theorem JetRank.row_ne (h : JetRank J) (i : Fin 4) : normalRow J i ≠ 0 := by
  let M : Transition45.Shape →L[ℝ] Transition45.Shape := ContinuousLinearMap.pi (normalRow J)
  have ker (v) (hv : M v = 0) : v = 0 := by
    apply h
    · exact congrFun hv 0
    intro j
    exact congrFun hv j.succ
  have inj : Function.Injective M := by
    intro u v hu
    exact sub_eq_zero.mp (ker (u-v) (by rw [map_sub,hu,sub_self]))
  have surj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=M.toLinearMap) rfl).mp inj
  obtain ⟨v,hv⟩ := surj (fun _ => 1)
  have e : normalRow J i v = 1 := congrFun hv i
  intro hz
  rw [hz] at e
  exact zero_ne_one e

structure CrossingMatrices (z : Roots) (J : Site → Active →L[ℝ] Marks45.Chart) : Prop where
  inv : ∀ i, Function.LeftInverse (J i)
    (aug (Marks45.model 0) (sites z i) (jetKernel z i) sigmaCLM)
  rank : JetRank J
  separate : Function.Injective (jetSpeed z (jetKernel z) J)
  cubic : ∀ j, jetOdd z (jetKernel z) J j ≠ 0

theorem CrossingMatrices.inputs (h : CrossingMatrices z J) : MatrixInputs z J :=
  ⟨h.inv,h.separate,h.rank.row_ne 0,fun j => h.rank.row_ne j.succ,h.cubic⟩

theorem CrossingMatrices.original (h : CrossingMatrices z J) (r : AtRoot z) (y : Center) :
    ∃ (w : Cubic) (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      w = SevenActual.cubicTarget z.x0 ∧
      (∀ i, sites z i ∈ u i) ∧
      SevenData (Sys y) validChart (discMap sigmaCLM piCLM) ((0,along0 w),init4 w) (sites z) W b ∧
      SignedNeighborhood W S (0,along0 w) (init4 w) ρ
        (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧
      FirstOrdinaryScope y w W b u S ρ :=
  original_of_matrices r (h.inputs.differentials r y h.rank) h.inputs

#print axioms JetRank.row_ne
#print axioms CrossingMatrices.inputs
#print axioms CrossingMatrices.original
end
end MF25.Crossing44.Reconstructed
