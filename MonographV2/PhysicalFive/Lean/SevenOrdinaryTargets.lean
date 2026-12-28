import SevenActualFinal

/-! Neighborhood and linear independence formulations of the simultaneous crossing. -/
namespace MF25.Crossing44
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open MF25.Crossing44.Reconstructed MF25.OrdinaryGauge Set Filter Topology Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

theorem physical_independent (y : Center) :
    LinearIndependent ℝ (fun i : Fin 4 => X^3*y.t^i.val) := by
  have dir (i j : Fin 4) : y.proj (lowIndex i) (X^3*y.t^j.val) = if i=j then 1 else 0 := by
    rw [mul_comm (X^3)]
    change y.proj (lowIndex i) (y.lift (lowIndex j)) = _
    rw [y.proj_lift]
    simp only [lowIndex,Fin.ext_iff]
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have h := congrArg (y.proj (lowIndex i)) hf
  simpa [map_sum,dir] using h

theorem physical_different (y : Center) {τ : ℝ} (ht : τ ≠ 0) (w : Cubic)
    (hw : w 9 = 4) (x : Transition45.Shape) :
    edge y τ w x ≠ IsolatedGaps.coordinates 45 y.origin := by
  intro he
  have h : (τ^3) • y.put (layer w x) = 0 := by
    unfold edge crossCoeff at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have e := (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)
  have q : y.put (0:Cubic) = 0 := by simp [Center.put]
  have hq := congrArg y.direction (e.trans q.symm)
  rw [y.right_inverse,y.right_inverse] at hq
  have h₉ := congrFun hq 9
  rw [layer_high _ _ (by decide),hw,Pi.zero_apply] at h₉
  norm_num at h₉

theorem generic_both {U : Set Marks45.Chart} {y : Center} {w : Cubic}
    {S : Params → Transition45.Shape} {ρ τ : ℝ} {σ : Signs} (ht : τ ≠ 0)
    (h : ActualRegions U y S w ρ τ σ) {O : Set Ambient}
    (ho : O ∈ 𝓝 (edge y τ w (path S (along0 w) τ))) :
    (∃ P ∈ O ∩ outerHall y S w ρ τ σ, FullCount U y τ σ P) ∧
    (∃ x ∈ region S (τ,along0 w) ρ σ,
      edge y τ w x ∈ O ∧ FullCount U y τ σ (edge y τ w x)) := by
  obtain ⟨_,_,cl,_,⟨A,ha,_,da,ga⟩,_,_,cl',_,⟨B,hb,_,db,gb⟩⟩ := h
  have h₁ := (closure_minimal da isClosed_closure) cl
  have h₂ := (closure_minimal db isClosed_closure) cl'
  have hf : Continuous (edge y τ w) := by
    have hq : edge y τ w = (fun x => pushed y τ (along0 w,x)) :=
      funext fun x => (pushed_edge y ht w x).symm
    rw [hq]
    exact (continuous_iff_continuousAt.mpr fun a => (pushed_analytic y τ a).continuousAt).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨P,hP,hA⟩ := mem_closure_iff_nhds.mp h₁ O ho
  obtain ⟨x,hx,hB⟩ := mem_closure_iff_nhds.mp h₂ (edge y τ w ⁻¹' O) (hf.continuousAt ho)
  exact ⟨⟨P,⟨hP,ha hA⟩,ga _ hA⟩,⟨x,hb hB,hx,gb _ hB⟩⟩

theorem physical_transverse (y : Center) {τ : ℝ} (ht : τ ≠ 0) (w : Cubic)
    (W : Params → Transition45.Shape) (x : Transition45.Shape)
    (hw : AnalyticAt ℝ W ((τ,along0 w),x))
    (ha : AnalyticAt ℝ (fun P => W (place τ (pulled y τ ht P))) (edge y τ w x))
    (hr : Transition45.Regular W ((τ,along0 w),x)) :
    ((fderiv ℝ (fun P => W (place τ (pulled y τ ht P))) (edge y τ w x)) ∘L
      fderiv ℝ (edge y τ w) x).IsInvertible := by
  have he : DifferentiableAt ℝ (edge y τ w) x := by
    have id : edge y τ w = fun a => pushed y τ (along0 w,a) :=
      funext fun a => (pushed_edge y ht w a).symm
    rw [id]
    exact (pushed_analytic y τ (along0 w,x)).differentiableAt.comp x
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) (along0 w) x).differentiableAt
  have e := (ha.differentiableAt.hasFDerivAt.comp x he.hasFDerivAt).fderiv
  have eq : (fun P => W (place τ (pulled y τ ht P))) ∘ edge y τ w =
      W ∘ (fun a => ((τ,along0 w),a)) := by
    funext a
    simp only [Function.comp_apply,pulled_edge]
    rfl
  rw [← e,eq]
  have d := (hw.differentiableAt.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) (τ,along0 w) x)).fderiv
  rw [d]
  exact hr

theorem simultaneous_nearby (y : Center) :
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
        ∀ σ : Signs,
          (∃ Q ∈ O ∩ outerHall y S w ρ τ σ, FullCount (⋃ i,u i) y τ σ Q) ∧
          (∃ x ∈ region S (τ,along0 w) ρ σ,
            edge y τ w x ∈ O ∧ FullCount (⋃ i,u i) y τ σ (edge y τ w x)) := by
  obtain ⟨_,_,w,W,b,u,S,ρ,_,_,_,signed,_,scope⟩ := nil_physical44_first y
  refine ⟨w,W,S,b,u,ρ,scope,?_⟩
  intro O hop hO
  obtain ⟨last,_,_,_,_,_,htend,_,_,he⟩ := scope
  have near := htend.eventually (hop.mem_nhds hO)
  obtain ⟨τ,⟨h,hP,hτ⟩,ht⟩ :=
    (((he.and (near.and (Metric.ball_mem_nhds (0:ℝ) signed.positive))).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and
      self_mem_nhdsWithin).exists
  have pos : 0 < τ := ht
  have halls := (h pos.ne').1
  have hb : (τ,along0 w) ∈ Metric.ball (0,along0 w) ρ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨hτ,signed.positive⟩
  have hw := signed.original _ (pair_in hb (Metric.mem_ball_self signed.positive))
  have hT := physical_transverse y pos.ne' w W (path S (along0 w) τ) hw
    (h pos.ne').2.1 (h pos.ne').2.2.1
  refine ⟨τ,pos,hP,physical_different y pos.ne' w last _,?_,hT,halls,
    fun σ => generic_both pos.ne' (halls.2.2.2 σ) (hop.mem_nhds hP)⟩
  rw [edge,make_cross,cross_top]

#print axioms physical_independent
#print axioms physical_different
#print axioms physical_transverse
#print axioms simultaneous_nearby
end
end MF25.Crossing44
