import OrdinaryFirstComplete
import SevenPhysicalDerivative

/-! Isolate the finite-center and sixteen-ray inputs. The existential result uses
one common family of walls, neighborhoods and inverse germs throughout. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45 Polynomial IsolatedGaps
open Set Filter Topology MF25.OrdinaryGauge Metric
open scoped Polynomial Asymptotics
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- The original first degree-44 conclusion includes the actual ordinary
targets, sixteen local regions on one common window, four polynomial
directions, analytic walls and persistent three regular programs. -/
def FirstOrdinaryScope (y:Center)(w:Cubic)(W:Params→Transition45.Shape)
 (b:Family Marks45.Chart)(u:Site→Set Marks45.Chart)(S:Params→Transition45.Shape)(ρ:ℝ):Prop :=
 w 9=4 ∧
 (∀i,IsOpen (u i)) ∧ (∀i j,i≠j→Disjoint (u i) (u j)) ∧
 0<ρ ∧
 AnalyticAt ℝ (path S (along0 w)) 0 ∧
 ((fun τ=>layer w (path S (along0 w) τ)-w) =O[𝓝 (0:ℝ)] (fun τ=>τ^2)) ∧
 Tendsto (fun τ=>edge y τ w (path S (along0 w) τ)) (𝓝 0) (𝓝 (IsolatedGaps.coordinates 45 y.origin)) ∧
 (∀τ:ℝ,∀x:Transition45.Shape,
  (ordinaryCross y τ (layer w x)).natDegree=44 ∧
  ordinaryCross y τ (layer w x)=y.origin+C (τ^3)*X^3*layerPoly y (layer w x)) ∧
 (∀τ:ℝ,∀x:Transition45.Shape,∀i:Fin 4,∀d:ℝ,
  crossCoeff y τ (layer w (x+Pi.single i d))-crossCoeff y τ (layer w x)=
    (τ^3*d) • IsolatedGaps.coordinates 45 (X^3*y.t^i.val)) ∧
 ∀ᶠ τ in 𝓝 (0:ℝ),∀ht:τ≠0,
  OriginalHalls (⋃i,u i) y w W S b ρ τ ht ∧
  AnalyticAt ℝ (fun P=>W (place τ (pulled y τ ht P))) (edge y τ w (path S (along0 w) τ)) ∧
  Transition45.Regular W ((τ,along0 w),path S (along0 w) τ) ∧
  (∀σ:Signs,∀P∈outerHall y S w ρ τ σ,
    (make P).natDegree=44 ∧ ∃R,PencilSelection.Program PencilSelection.initial 7 R ∧ make P∈R) ∧
  (∀ᶠ P in 𝓝 (edge y τ w (path S (along0 w) τ)),
   ∀i:Fin 3,
     let q:=place τ (pulled y τ ht P)
     AnalyticAt ℝ (fun Q=>b (ordinary i) () (place τ (pulled y τ ht Q))) P ∧
     Transition45.Regular (Sys y) (q,b (ordinary i) () q) ∧
       b (ordinary i) () q∈marksIn y τ (⋃i,u i) P)


def Normals (y : Center) (w : Cubic) (z : Site → Marks45.Chart) (L : Fin 3 → Active →L[ℝ] ℝ) :=
  actualNormals y.a y.b y.c (rootParams w) z L

structure FiniteInputs (y : Center) (w : Cubic) (z : Site → Marks45.Chart)
    (L : Fin 3 → Active →L[ℝ] ℝ) : Prop where
  last : w 9 = 4
  separate : Function.Injective z
  center : ∀ i, Marks45.model 0 (z i) = nil w
  regular : ∀ i : Fin 3 ⊕ Unit, Marks45.Regular (Marks45.model 0) (z (.inl i))
  strict : ∀ i, i ≠ contactSite → Marks45.Strict (z i)
  double : (z contactSite).2.2.2.1 = 0 ∧ (z contactSite).2.2.2.2 = 0 ∧
    Marks45.pivot (z contactSite).1 ≠ 0
  folds : ∀ j, MixedTest (Sys y) (rootParams w) (z (mixed j)) (Normals y w z L j.succ)
  rank : FullRank (Normals y w z L)

variable {y : Center} {w : Cubic} {z : Site → Marks45.Chart} {L : Fin 3 → Active →L[ℝ] ℝ}

theorem FiniteInputs.seven (h : FiniteInputs y w z L) :
    SevenTests (Sys y) validChart sigmaCLM piCLM (rootParams w) z (Normals y w z L) := by
  apply seven_tests_of_actual L h.separate
  · intro i
    exact ⟨transition_nil_center _ _ _ _ _ 0 (h.center _),transition_model_analytic _ _ _ _,
      (nil_regular_iff _ _ _ _ _ _).mpr (h.regular i)⟩
  · intro i
    exact h.strict _ (by intro he; cases he)
  · exact h.double
  · intro j
    exact h.strict _ (by intro he; cases he)
  exact h.folds

structure Germs (y : Center) (w : Cubic) (z : Site → Marks45.Chart)
    (L : Fin 3 → Active →L[ℝ] ℝ) (W : Params → Transition45.Shape) (b : Family Marks45.Chart)
    (u : Site → Set Marks45.Chart) (S : Params → Transition45.Shape) (ρ : ℝ) : Prop where
  data : SevenData (Sys y) validChart (discMap sigmaCLM piCLM) (rootParams w) z W b
  op : ∀ i, IsOpen (u i) ∧ z i ∈ u i
  sep : ∀ i j, i ≠ j → Disjoint (u i) (u j)
  signed : SignedNeighborhood W S (0,along0 w) (init4 w) ρ
    (Window (⋃ i,u i) (Sys y) validChart (Shp y) positionProduct W b)
  normals : ∃ d : Transition45.Shape, (∀ i, d i ≠ 0) ∧
    ∀ q i, fderiv ℝ W (rootParams w) q i = d i * Normals y w z L i q
  folds : ∀ j, ∃ R : Params × ℝ → Marks45.Chart, AnalyticAt ℝ R (rootParams w,0) ∧
    R (rootParams w,0) = z (mixed j) ∧ ∀ i q, b (mixed j) i q = R (q,radical i (W q j.succ))

theorem FiniteInputs.original_germs (h : FiniteInputs y w z L) :
    ∃ W b u S ρ, Germs y w z L W b u S ρ ∧
      (Witnessed ρ S b (Shp y) positionProduct (0,along0 w) →
        FirstOrdinaryScope y w W b u S ρ) := by
  have st : Still (Normals y w z L) := actual_normals_still _ _ _ _ _ _ _
  have test := h.seven
  unfold rootParams at test
  obtain ⟨W,b,u,S,ρ,data,op,sep,signed,ha,rate₀,hc,d,rad⟩ :=
    test.transition_radical h.rank st (transition_shape_analytic y.a y.b y.c)
      position_product_analytic (A:=fun _ => Set.univ) (fun _ => univ_mem)
  have op' : ∀ i, IsOpen (u i) ∧ z i ∈ u i := fun i => ⟨(op i).1,(op i).2.1⟩
  refine ⟨W,b,u,S,ρ,⟨data,op',sep,signed,d,rad⟩,?_⟩
  intro witness
  have halls := carry_conclusion _ y w W S b ρ (hc witness)
  have tr := actual_three_near y w S b (⋃ i,u i)
    (normalized_three y w sigmaCLM piCLM z _ W b u op' test data)
    ha.continuousAt (show path S (along0 w) 0 = init4 w from signed.chart.start)
  refine ⟨h.last,fun i => (op i).1,sep,signed.positive,ha,rate w _ rate₀,
    cross_tendsto y ha.continuousAt,
    fun τ _ => ⟨cross_top y τ _,cross_expression y τ _⟩,four_true_directions y w,?_⟩
  filter_upwards [halls,tr,Metric.ball_mem_nhds (0:ℝ) signed.positive] with τ hH hTr hτ
  intro ht
  have hb : (τ,along0 w) ∈ ball (0,along0 w) ρ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hτ,signed.positive⟩
  have hR := signed.open_at _ (pair_in hb (mem_ball_self signed.positive))
  exact ⟨hH ht,wall_analytic_at_center y w W S ρ τ ht signed hτ,hR,
    fun σ _ hP => every_ordinary_in_hall _ y S w ρ τ ht σ ((hH ht).2.2.2 σ) hP,hTr ht⟩

theorem physical_first_of_centers_and_rays (h : FiniteInputs y w z L)
    (rays : ∀ W b u S ρ, Germs y w z L W b u S ρ →
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w)) :
    ∃ W b u S ρ, Germs y w z L W b u S ρ ∧
      Witnessed ρ S b (Shp y) positionProduct (0,along0 w) ∧ FirstOrdinaryScope y w W b u S ρ := by
  obtain ⟨W,b,u,S,ρ,g,k⟩ := h.original_germs
  have hw := rays W b u S ρ g
  exact ⟨W,b,u,S,ρ,g,hw,k hw⟩

#print axioms FiniteInputs.seven
#print axioms FiniteInputs.original_germs
#print axioms physical_first_of_centers_and_rays
end
end MF25.Crossing44.Reconstructed
