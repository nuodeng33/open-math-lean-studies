import SevenOrdinaryTargets
import ProgramPoint

/-! All three persistent charts at the common crossing have actual analytic
weights on the same neighborhood of the ordinary target. -/
namespace MF25.Crossing44
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open MF25.OrdinaryGauge MF25.OrdinaryGauge.AnalyticProgram
open MF25.Crossing44.Reconstructed Set Filter Topology Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

def live (y : Center) (τ : ℝ) (ht : τ ≠ 0) (b : Family Marks45.Chart)
    (i : Fin 3) (Q : Ambient) := b (ordinary i) () (place τ (pulled y τ ht Q))

def OnShared (y : Center) (τ : ℝ) (ht : τ ≠ 0) (P : Ambient)
    (b : Family Marks45.Chart) (u : Site → Set Marks45.Chart) :=
  ∃ U : Set Ambient, IsOpen U ∧ P ∈ U ∧ (∀ Q ∈ U, Q 44 ≠ 0) ∧
    ∀ i : Fin 3,
      let s := live y τ ht b i
      (∀ Q ∈ U, AnalyticAt ℝ s Q ∧
        Transition45.Regular (Sys y) (place τ (pulled y τ ht Q),s Q) ∧
        s Q ∈ marksIn y τ (⋃ j,u j) Q) ∧
      Layout U make (upper y τ s) (lower y τ s)

theorem across_windows {y : Center} {w : Cubic} {W S : Params → Transition45.Shape}
    {b : Family Marks45.Chart} {u : Site → Set Marks45.Chart} {ρ : ℝ}
    (h : FirstOrdinaryScope y w W b u S ρ) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ ht : τ ≠ 0,
      OnShared y τ ht (edge y τ w (path S (along0 w) τ)) b u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he⟩ := h
  filter_upwards [he] with τ hτ ht
  let P := edge y τ w (path S (along0 w) τ)
  have hp : P 44 ≠ 0 := by unfold P;rw [edge,(cross_high ..).1];exact one_ne_zero
  have hv := (coord_at P 44).continuousAt.eventually_ne hp
  have hk := (hτ ht).2.2.2.2
  obtain ⟨U,hU,o,m⟩ := mem_nhds_iff.mp (hv.and hk)
  have nonzero := fun Q hQ => (hU (show Q ∈ U from hQ)).1
  refine ⟨U,o,m,nonzero,fun i => ⟨fun _ hQ => (hU hQ).2 i,?_⟩⟩
  exact select_lines o ht nonzero (fun _ hQ => ((hU hQ).2 i).1)
    (fun _ hQ => ((hU hQ).2 i).2.2.2)

theorem simultaneous_analytic_lines (y : Center) :
    ∃ (w : Cubic) (W S : Params → Transition45.Shape) (b : Family Marks45.Chart)
      (u : Site → Set Marks45.Chart) (ρ : ℝ),
    FirstOrdinaryScope y w W b u S ρ ∧
    ∀ O : Set Ambient, IsOpen O → IsolatedGaps.coordinates 45 y.origin ∈ O →
      ∃ τ : ℝ, ∃ ht : 0 < τ,
        let P := edge y τ w (path S (along0 w) τ)
        P ∈ O ∧ P ≠ IsolatedGaps.coordinates 45 y.origin ∧
        (make P).natDegree = 44 ∧
        ((fderiv ℝ (fun Q => W (place τ (pulled y τ ht.ne' Q))) P) ∘L
          fderiv ℝ (edge y τ w) (path S (along0 w) τ)).IsInvertible ∧
        OriginalHalls (⋃ i,u i) y w W S b ρ τ ht.ne' ∧
        OnShared y τ ht.ne' P b u ∧
        ∀ σ : Signs,
          (∃ Q ∈ O ∩ outerHall y S w ρ τ σ, FullCount (⋃ i,u i) y τ σ Q) ∧
          (∃ x ∈ region S (τ,along0 w) ρ σ,
            edge y τ w x ∈ O ∧ FullCount (⋃ i,u i) y τ σ (edge y τ w x)) := by
  obtain ⟨_,_,w,W,b,u,S,ρ,_,_,_,signed,_,scope⟩ := nil_physical44_first y
  refine ⟨w,W,S,b,u,ρ,scope,?_⟩
  intro O hop hO
  have live_near := across_windows scope
  obtain ⟨last,_,_,_,_,_,htend,_,_,he⟩ := scope
  have near := htend.eventually (hop.mem_nhds hO)
  obtain ⟨τ,⟨⟨h,hlive⟩,hP,hτ⟩,ht⟩ :=
    ((((he.and live_near).and (near.and (Metric.ball_mem_nhds (0:ℝ) signed.positive))).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and
      self_mem_nhdsWithin).exists
  have pos : 0 < τ := ht
  have halls := (h pos.ne').1
  have hb : (τ,along0 w) ∈ Metric.ball (0,along0 w) ρ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hτ,signed.positive⟩
  have hw := signed.original _ (pair_in hb (Metric.mem_ball_self signed.positive))
  have hT := physical_transverse y pos.ne' w W (path S (along0 w) τ) hw
    (h pos.ne').2.1 (h pos.ne').2.2.1
  refine ⟨τ,pos,hP,physical_different y pos.ne' w last _,?_,hT,halls,hlive pos.ne',
    fun σ => generic_both pos.ne' (halls.2.2.2 σ) (hop.mem_nhds hP)⟩
  rw [edge,make_cross,cross_top]

#print axioms across_windows
#print axioms simultaneous_analytic_lines
end
end MF25.Crossing44
