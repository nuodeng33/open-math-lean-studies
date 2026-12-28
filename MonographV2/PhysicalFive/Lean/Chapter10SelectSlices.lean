import Chapter10SelectRetain

/-! Generic counts near a center where only the retained walls are prescribed. -/
namespace StructureCompetition.Transition45.Retained
open Set Metric Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def fill (a : Shape) (σ : Signs) : Signs :=
  fun i => if a i = 0 then σ i else decide (0 < a i)

theorem fill_sector {a : Shape} {r : ℝ} (ha : a ∈ ball (0:Shape) r) (σ : Signs) :
    a ∈ closure (sector (fill a σ) r) := by
  let v := signPoint (fill a σ) 1
  let f := fun t : ℝ => a + t • v
  have hc : Continuous f := by unfold f; fun_prop
  have h : Tendsto f (𝓝[>] 0) (𝓝 a) := by
    have h0 : f 0 = a := by simp [f]
    simpa only [h0] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply mem_closure_of_tendsto h
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, h.eventually (isOpen_ball.eventually_mem ha)] with t ht hm
  refine ⟨hm,?_⟩
  intro i
  change if fill a σ i then 0 < a i + t * v i else a i + t * v i < 0
  rcases lt_trichotomy (a i) 0 with neg | eq | pos'
  · simp [v,signPoint,fill,neg.ne,not_lt_of_ge neg.le]
    linarith
  · cases s : σ i <;> simp [v,signPoint,fill,eq,s] <;> linarith
  · simp [v,signPoint,fill,pos'.ne',pos']
    linarith

def atWalls (I : Mask) (a : Shape) : Prop :=
  a 0 = 0 ∧ ∀ i ∈ I, a i.succ = 0

theorem retained_side {I : Mask} {a x : Shape} {σ : Signs}
    (ha : atWalls I a) (h : chamber (fill a σ) x) : signsAt I σ x := by
  constructor
  · simpa only [fill,ha.1,ite_true] using h 0
  intro i
  simpa only [fill,ha.2 i.val i.property,ite_true] using h i.val.succ

variable {P X Y M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
    {I : Mask} {r : ℝ}
    {F : (P × Shape) × X → Y} {G : Set ((P × Shape) × X)}
    {b : ∀ i, Tag i → P × Shape → X} {U E : Set X}
    {m : (P × Shape) × X → M} {k : (P × Shape) × X → ℝ}

def ChamberCounts (F : (P × Shape) × X → Y) (G : Set ((P × Shape) × X))
    (m : (P × Shape) × X → M) (k : (P × Shape) × X → ℝ)
    (W : P × Shape → Shape) (E : Set X) (q : P × Shape) (I : Mask) (σ : Signs) :=
  ∃ A B : Set Shape, B ⊆ A ∧ IsOpen A ∧ IsOpen B ∧ A ⊆ closure B ∧ q.2 ∈ closure A ∧
    (∀ v ∈ A, signsAt I σ (W (q.1,v)) ∧
      (validFiber E F G (q.1,v)).Finite ∧ (validFiber E F G (q.1,v)).ncard = total I σ) ∧
    ∀ v ∈ B, (seen E F G m (q.1,v)).Finite ∧ (seen E F G m (q.1,v)).ncard = total I σ ∧
      ∀ a ∈ validFiber E F G (q.1,v), k ((q.1,v),a) ≠ 0

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem selected_slices
    (s : SignedNeighborhood W S p x r (Window U F G m k W b)) (w : Witnessed r S b m k p)
    (sub : E ⊆ U)
    (h : ∀ᶠ q in 𝓝 (p,x), ∀ σ, signsAt I σ (W q) →
      (validFiber E F G q).Finite ∧ (validFiber E F G q).ncard = total I σ) :
    ∀ᶠ q in 𝓝 (p,x), atWalls I (W q) → ∀ σ, ChamberCounts F G m k W E q I σ := by
  let N := {q : P × Shape | ∀ σ, signsAt I σ (W q) →
      (validFiber E F G q).Finite ∧ (validFiber E F G q).ncard = total I σ}
  obtain ⟨T,hT,oT,mT⟩ := _root_.mem_nhds_iff.mp (show N ∈ 𝓝 (p,x) from h)
  have f : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  have hW : Tendsto W (𝓝 (p,x)) (𝓝 0) := by
    simpa only [s.chart.image] using s.chart.analytic.continuousAt.tendsto
  filter_upwards [s.chart.left, f.eventually (ball_mem_nhds _ s.positive),
    hW.eventually (ball_mem_nhds _ s.positive), f.eventually (s.witness w), oT.mem_nhds mT]
    with q hq hp hw ww ht
  intro a σ
  let τ := fill (W q) σ
  obtain ⟨op,_,_,incident⟩ := s.incident hp τ
  have hc : ContinuousAt (fun v => S (q.1,v)) (W q) :=
    (s.analytic _ (pair_in hp hw)).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl
  have reach : q.2 ∈ closure (region S q.1 r τ) := by
    have e := mem_closure_image hc (fill_sector hw σ)
    exact hq ▸ e
  obtain ⟨B,subB,opB,denseB,db⟩ := (s.slice hp ww τ).2
  let L := {v : Shape | (q.1,v) ∈ T}
  have oL : IsOpen L := oT.preimage (continuous_const.prodMk continuous_id)
  have main (v : Shape) (hv : v ∈ L ∩ region S q.1 r τ) :
      signsAt I σ (W (q.1,v)) ∧ (validFiber E F G (q.1,v)).Finite ∧
      (validFiber E F G (q.1,v)).ncard = total I σ := by
    have side := retained_side a (incident _ hv.2).2
    exact ⟨side,hT hv.1 _ side⟩
  refine ⟨L ∩ region S q.1 r τ, L ∩ B, (fun _ h' => ⟨h'.1,subB h'.2⟩),
    oL.inter op,oL.inter opB,?_,oL.inter_closure ⟨ht,reach⟩,main,?_⟩
  · exact fun _ hv => oL.inter_closure ⟨hv.1,denseB hv.2⟩
  intro v hv
  have i := subB hv.2
  obtain ⟨a₁,a₂,a₃⟩ := restrict_shapes sub (s.zone hp i) (db v hv.2)
  exact ⟨a₁,a₂.trans (main v ⟨hv.1,i⟩).2.2,a₃⟩

#print axioms selected_slices
end
end StructureCompetition.Transition45.Retained
