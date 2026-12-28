import SevenPhysicalPositions
import SevenActualRead

/-! All seven centers solve the same 39 actual equations at one and the same
real algebraic cubic. Regularity, mixed tests and ray separation are isolated
as the remaining inputs of the conditional reduction. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open Filter Topology Set
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem sites_nil (z : Roots) (r : AtRoot z) (i : Site) :
    Marks45.model 0 (sites z i) = nil (SevenActual.cubicTarget z.x0) := by
  apply SevenActual.physical_39 r.hy r.hp (decoded_listed z r _) (decoded_listed z r _)
  by_cases h : i = contactSite
  · subst i
    exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl (sites_distinct_arms z i h)

theorem sites_zero (y : Center) (z : Roots) (r : AtRoot z) (i : Site) :
    Sys y (rootParams (SevenActual.cubicTarget z.x0),sites z i) = 0 :=
  transition_nil_center _ _ _ _ _ 0 (sites_nil z r i)

theorem seven_centers_39 :
    ∃ z : Roots, AtRoot z ∧
      let w := SevenActual.cubicTarget z.x0
      w 9 = 4 ∧ Function.Injective (sites z) ∧
        (∀ i, Marks45.model 0 (sites z i) = nil w) ∧
        (∀ i, Marks45.shape 0 (sites z i) = ![-1,1,0,-1]) ∧
        (∀ y : Center, ∀ i, Sys y (rootParams w,sites z i) = 0) ∧
        (∀ i, i ≠ contactSite → Marks45.Strict (sites z i)) ∧
        (sites z contactSite).2.2.2.1 = 0 ∧ (sites z contactSite).2.2.2.2 = 0 ∧
          Marks45.pivot (sites z contactSite).1 ≠ 0 := by
  obtain ⟨z,r⟩ := root_exists
  exact ⟨z,r,SevenActual.target_last r.hy,sites_inj z,sites_nil z r,
    sites_shape z r,fun y => sites_zero y z r,sites_strict z r,sites_double z r⟩

def actualW (z : Roots) := SevenActual.cubicTarget z.x0

structure DifferentialInputs (y : Center) (z : Roots) (L : Fin 3 → Active →L[ℝ] ℝ) : Prop where
  regular : ∀ i : Fin 3 ⊕ Unit, Marks45.Regular (Marks45.model 0) (sites z (.inl i))
  folds : ∀ j, MixedTest (Sys y) (rootParams (actualW z)) (sites z (mixed j))
    (Normals y (actualW z) (sites z) L j.succ)
  rank : FullRank (Normals y (actualW z) (sites z) L)

theorem DifferentialInputs.at_centers {y : Center} {z : Roots} {L : Fin 3 → Active →L[ℝ] ℝ}
    (h : DifferentialInputs y z L) (r : AtRoot z) :
    FiniteInputs y (actualW z) (sites z) L :=
  ⟨SevenActual.target_last r.hy,sites_inj z,sites_nil z r,h.regular,sites_strict z r,
    sites_double z r,h.folds,h.rank⟩

theorem original_of_differentials_and_separation (y : Center)
    (tests : ∀ z : Roots, AtRoot z → ∃ L, DifferentialInputs y z L)
    (rays : ∀ z : Roots, AtRoot z → ∀ L, DifferentialInputs y z L →
      ∀ W b u S ρ, Germs y (actualW z) (sites z) L W b u S ρ →
        Witnessed ρ S b (Shp y) positionProduct (0,along0 (actualW z))) :
    ∃ z : Roots, AtRoot z ∧
    ∃ (w : Cubic) (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      w = SevenActual.cubicTarget z.x0 ∧
      (∀ i,sites z i ∈ u i) ∧
      SevenData (Sys y) validChart (discMap sigmaCLM piCLM) ((0,along0 w),init4 w) (sites z) W b ∧
      SignedNeighborhood W S (0,along0 w) (init4 w) ρ
        (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b) ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧
      FirstOrdinaryScope y w W b u S ρ := by
  obtain ⟨z,r⟩ := root_exists
  obtain ⟨L,h⟩ := tests z r
  obtain ⟨W,b,u,S,ρ,g,hw,k⟩ :=
    physical_first_of_centers_and_rays (h.at_centers r) (rays z r L h)
  exact ⟨z,r,_,W,b,u,S,ρ,rfl,fun i => (g.op i).2,g.data,g.signed,hw,k⟩

#print axioms sites_nil
#print axioms seven_centers_39
#print axioms DifferentialInputs.at_centers
#print axioms original_of_differentials_and_separation
end
end MF25.Crossing44.Reconstructed
