import PhysicalFirstConclusion

/-! The same three inverse branches are analytic across all walls, in the whole
ordinary target space, and realize programs there. -/
namespace MF25.OrdinaryGauge
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open MF25.Crossing44 Set Filter Topology Metric
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def ThreeNear (y : Center) (w : Cubic) (b : Family Marks45.Chart) (U : Set Marks45.Chart) :=
  ∀ᶠ q in 𝓝 (rootParams w), ∀ i : Fin 3,
    AnalyticAt ℝ (b (ordinary i) ()) q ∧
    Regular (Sys y) (q,b (ordinary i) () q) ∧
    b (ordinary i) () q ∈ validFiber U (Sys y) validChart q

theorem normalized_three (y : Center) (w : Cubic) (α β : Marks45.Chart →L[ℝ] ℝ)
    (s : Site → Marks45.Chart) (N : Fin 4 → Params → ℝ) (W : Params → Transition45.Shape)
    (b : Family Marks45.Chart) (u : Site → Set Marks45.Chart)
    (op : ∀ i, IsOpen (u i) ∧ s i ∈ u i)
    (test : SevenTests (Sys y) validChart α β (rootParams w) s N)
    (data : SevenData (Sys y) validChart (discMap α β) (rootParams w) s W b) :
    ThreeNear y w b (⋃ i, u i) := by
  apply Filter.eventually_all.mpr
  intro i
  have hi := test.regular (.inl i)
  obtain ⟨an,br⟩ := data.regular (.inl i)
  have hr := br.graph.eventually (hi.regular.near hi.analytic)
  have hg := br.graph (data.strict i)
  have hin : ∀ᶠ q in 𝓝 (rootParams w), b (ordinary i) () q ∈ u (ordinary i) := by
    exact br.graph.eventually
      ((op (ordinary i)).1.preimage continuous_snd |>.mem_nhds (op (ordinary i)).2)
  filter_upwards [an.eventually_analyticAt,hr,hg,hin,br.solves] with q h1 h2 h3 h4 h5
  exact ⟨h1,h2,mem_iUnion.mpr ⟨ordinary i,h4⟩,h3,h5⟩

theorem center_positive (y : Center) (τ : ℝ) (w : Cubic) (x : Transition45.Shape) :
    0 < edge y τ w x 44 := by
  rw [edge,(cross_high ..).1]
  exact zero_lt_one

theorem actual_three_near (y : Center) (w : Cubic) (S : Params → Transition45.Shape)
    (b : Family Marks45.Chart) (U : Set Marks45.Chart)
    (hn : ThreeNear y w b U) (hc : ContinuousAt (path S (along0 w)) 0)
    (he : path S (along0 w) 0 = init4 w) :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ ht : τ ≠ 0,
      ∀ᶠ P in 𝓝 (edge y τ w (path S (along0 w) τ)), ∀ i : Fin 3,
        let q := place τ (pulled y τ ht P)
        AnalyticAt ℝ (fun Q => b (ordinary i) () (place τ (pulled y τ ht Q))) P ∧
        Regular (Sys y) (q,b (ordinary i) () q) ∧ b (ordinary i) () q ∈ marksIn y τ U P := by
  have ht' : Tendsto (common S (along0 w)) (𝓝 0) (𝓝 (rootParams w)) := by
    unfold rootParams
    rw [← he]
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds hc
  unfold ThreeNear at hn
  filter_upwards [ht'.eventually hn.eventually_nhds] with τ hτ
  intro ht
  let E := edge y τ w (path S (along0 w) τ)
  have hE : 0 < E 44 := center_positive ..
  have hlim : Tendsto (fun P => place τ (pulled y τ ht P)) (𝓝 E)
      (𝓝 (common S (along0 w) τ)) := by
    have h := (place_analytic τ _).continuousAt.comp (pulled_analytic y ht hE).continuousAt
    have e : place τ (pulled y τ ht E) = common S (along0 w) τ := by
      unfold E
      rw [pulled_edge]
      rfl
    rw [← e]
    exact h.tendsto
  have pos : ∀ᶠ P in 𝓝 E, 0 < P 44 :=
    (isOpen_lt continuous_const (continuous_apply (44 : Fin 45))).mem_nhds hE
  filter_upwards [hlim.eventually hτ,pos] with P hP hp
  intro i
  obtain ⟨a,r,k⟩ := hP i
  have hq := (place_analytic τ _).comp (pulled_analytic y ht hp)
  have hab := a.comp_of_eq hq rfl
  refine ⟨hab,r,?_⟩
  rw [marksIn_eq U y ht]
  exact k

theorem wall_analytic_at_center (y : Center) (w : Cubic) (W S : Params → Transition45.Shape)
    (ρ τ : ℝ) (ht : τ ≠ 0) {V : Set Params}
    (signed : SignedNeighborhood W S (0,along0 w) (init4 w) ρ V)
    (hτ : τ ∈ ball (0:ℝ) ρ) :
    AnalyticAt ℝ (fun P => W (place τ (pulled y τ ht P)))
      (edge y τ w (path S (along0 w) τ)) := by
  have hb : (τ,along0 w) ∈ ball (0,along0 w) ρ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hτ,signed.positive⟩
  have hw : AnalyticAt ℝ W (common S (along0 w) τ) :=
    signed.original _ (pair_in hb (mem_ball_self signed.positive))
  have hp := center_positive y τ w (path S (along0 w) τ)
  apply hw.comp_of_eq ((place_analytic τ _).comp (pulled_analytic y ht hp))
  rw [Function.comp_apply,pulled_edge]
  rfl

#print axioms normalized_three
#print axioms actual_three_near
#print axioms wall_analytic_at_center
end
end MF25.OrdinaryGauge
