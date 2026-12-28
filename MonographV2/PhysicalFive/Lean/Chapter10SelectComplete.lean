import Chapter10SelectWindows
import Chapter10SelectProjective
import Chapter10SelectStable

/-! The same selected neighborhoods carry the local counts and exhaust
all solutions in each prescribed positive-spacing compact range near the
selected target and shape. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open Physical45.CompensationRoots.Chosen
open Selection (assign mask)
open Retained (Node embed atWalls ChamberCounts total)
open Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def ExhaustiveScope (y : Center) (z : Roots) (r : AtRoot z)
    (W : Params → Transition45.Shape) (U : Set Marks45.Chart) (I : Finset (Fin 3)) :=
  ∃ E ⊆ U, IsOpen E ∧ (∀ i : Node I, sites z (embed i) ∈ E) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := mask I t
      let b := current z r d
      let p := b.p
      p = assign z.x0 (finitePos z) d ∧
      Selection.errors z.x0 (finitePos z) p.param = d ∧
      p.target z.x0 9 = 4 ∧ adjusted z r d = rootParams (p.target z.x0) ∧
      atWalls I (W (adjusted z r d)) ∧
      (∀ σ, ChamberCounts (Sys y) validChart (Shp y) positionProduct W E (adjusted z r d) I σ) ∧
      (∀ a : Marks45.Chart,
        (0 < Marks45.discriminant a ∧ Marks45.shape 0 a = centralShape ∧
          Marks45.model 0 a = nil (p.target z.x0)) ↔
        ∃ v V, v < V ∧ membership z I v ∧ membership z I V ∧ a = Chosen.chart b z.x0 v V) ∧
      (∀ K : Set Marks45.Chart, IsCompact K → (∀ a ∈ K, 0 < Marks45.discriminant a) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in 𝓝 ((0:Marks45.TableEntries), nil (p.target z.x0)),
        ∀ a ∈ K, Marks45.model q.1 a = q.2 →
          (dist (Marks45.shape 0 a) centralShape ≤ ε ∨
            dist (Marks45.shape q.1 a) centralShape ≤ ε) →
          a ∈ E ∧ Marks45.Strict a ∧ a.1 0 ≠ 0)

theorem SelectionScope.exhaustive {y : Center} {z : Roots} {r : AtRoot z}
    {W : Params → Transition45.Shape} {U : Set Marks45.Chart} {I : Finset (Fin 3)}
    (h : SelectionScope y z r W U I) : ExhaustiveScope y z r W U I := by
  obtain ⟨E,sub,op,inc,near⟩ := h
  refine ⟨E,sub,op,inc,?_⟩
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,near,selected_compact z r I op inc] with t ht data all
  obtain ⟨a,e,f,g,j,k⟩ := data
  refine ⟨a,e,f,g,j,k,?_,?_⟩
  · intro A
    have m := full_iff (current z r (mask I t)) z r I ht.ne' a A
    rw [same_target] at m
    exact m
  · rw [same_target] at all
    exact all

variable {z : Roots} {J : Site → Active →L[ℝ] Marks45.Chart}

theorem CrossingMatrices.exhaustive_selection
    (h : CrossingMatrices z J) (r : AtRoot z) (y : Center) :
    ∃ (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
        (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ),
      FirstOrdinaryScope y (actualW z) W b u S ρ ∧
      (∀ I, ExhaustiveScope y z r W (⋃ i,u i) I) ∧
      ∀ n : Fin 11, ∃ I σ, total I σ = n.val ∧
        ExhaustiveScope y z r W (⋃ i,u i) I := by
  obtain ⟨W,b,u,S,ρ,_,_,_,_,ordinary,sel,_⟩ := h.original_with_selection r y
  refine ⟨W,b,u,S,ρ,ordinary,fun I => (sel I).exhaustive,?_⟩
  intro n
  obtain ⟨I,σ,eq⟩ := Retained.all_eleven n
  exact ⟨I,σ,eq,(sel I).exhaustive⟩

#print axioms CrossingMatrices.exhaustive_selection
end
end MF25.Crossing44.Reconstructed
