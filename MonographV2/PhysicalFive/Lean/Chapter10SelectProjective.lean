import Chapter10SelectForms

/-! Absence of projective roots outside the prescribed neighborhoods. -/
namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

open Set Filter Topology BoxCheck.Four

private theorem clear_cont (y : ℝ) (p : Datum) :
    Continuous (fun t : Changes × ℝ => cleared y p t.1 t.2) := by
  dsimp only [cleared, upperNumerator, upperWhole, upperOff, upperDen, addPoly]
  fun_prop

def GoodPair (y : ℝ) (p : Datum) (U : Set ℝ) (c : Changes) (x : Direction) : Prop :=
  x.1 ≠ 0 ∧ pivot y c (ratio x) ≠ 0 ∧ 0 < discr y c (ratio x) ∧
    (cleared y p c (ratio x) ≠ 0 ∨ ratio x ∈ U)

private theorem chart_cont (G : Changes → ℝ → ℝ)
    (hG : Continuous (fun t : Changes × ℝ => G t.1 t.2)) {z : Changes × Direction}
    (hr : ContinuousAt (fun t : Changes × Direction => ratio t.2) z) :
    ContinuousAt (fun t : Changes × Direction => G t.1 (ratio t.2)) z := by
  let f := fun t : Changes × Direction => (t.1,ratio t.2)
  have h : ContinuousAt f z := continuousAt_fst.prodMk hr
  have h' := hG.continuousAt (x:=f z)
  exact h'.comp h

private theorem good_open (y : ℝ) (p : Datum) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {z : Changes × Direction | GoodPair y p U z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hx,hh,hd,he⟩
  have hx' : ContinuousAt (fun t : Changes × Direction => t.2.1) z := by fun_prop
  have hr : ContinuousAt (fun t : Changes × Direction => ratio t.2) z := by
    unfold ratio
    exact ContinuousAt.div (by fun_prop) hx' hx
  have cp : ContinuousAt (fun t : Changes × Direction => pivot y t.1 (ratio t.2)) z := by
    unfold pivot upperDen addPoly
    fun_prop
  have cd : ContinuousAt (fun t : Changes × Direction => discr y t.1 (ratio t.2)) z := by
    unfold discr addPoly
    fun_prop
  have ce : ContinuousAt (fun t : Changes × Direction => cleared y p t.1 (ratio t.2)) z := by
    exact chart_cont (cleared y p) (clear_cont y p) hr
  have last : ∀ᶠ t : Changes × Direction in 𝓝 z,
      cleared y p t.1 (ratio t.2) ≠ 0 ∨ ratio t.2 ∈ U := by
    rcases he with e | e
    · exact (ce.eventually_ne e).mono (fun _ h => Or.inl h)
    · exact (hr.eventually (hU.eventually_mem e)).mono (fun _ h => Or.inr h)
  exact (hx'.eventually_ne hx).and ((cp.eventually_ne hh).and
    ((cd.eventually (lt_mem_nhds hd)).and last))

private theorem good_base (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {t : ℝ} (ht : t ≠ 0) {U : Set ℝ} (h0 : 0 ∈ U)
    (hI : ∀ i ∈ I, finitePos z i ∈ U) {x : Direction}
    (hn : x ≠ 0) (h : form (base z.x0) x = 0) :
    GoodPair z.x0 (assign z.x0 (finitePos z) (mask I t)) U 0 x := by
  obtain ⟨hx,hv⟩ := form_roots z r hn h
  have hv' : Allowed z.x0 (ratio x) := hv.imp_right (roots_complete z r _).mpr
  refine ⟨hx,?_,?_,?_⟩
  · simpa [pivot, addPoly] using upperDen_guard r.hy hv'
  · simpa [discr, addPoly] using discriminant_all r.hy (ratio x)
  rcases hv with e | ⟨i,e⟩
  · exact Or.inr (e.symm ▸ h0)
  rw [e]
  by_cases hi : i ∈ I
  · exact Or.inr (hI _ hi)
  left
  rw [cleared_finite r.hy r.hp (roots_positions z r)]
  exact mul_ne_zero (upper_whole_guard r.hy (Or.inr (finite_test z r i)))
    (mt (mask_iff I ht i).mp hi)

private theorem good_scale {y : ℝ} {p : Datum} {U : Set ℝ} {c : Changes}
    {t : ℝ} (ht : t ≠ 0) {x : Direction} :
    GoodPair y p U c (t • x) → GoodPair y p U c x := by
  have hr : ratio (t • x) = ratio x := by
    change (t*x.2)/(t*x.1) = x.2/x.1
    exact mul_div_mul_left _ _ ht
  unfold GoodPair
  rw [hr]
  rintro ⟨hx,h⟩
  exact ⟨fun he => hx (show t*x.1 = 0 by rw [he, mul_zero]), h⟩

/-- Every nearby projective position lies in the reciprocal chart, with both
pivots safe. If it also satisfies the cleared upper equation then it belongs to
any prescribed open union of neighborhoods of zero and the retained roots. -/
theorem all_positions (z : Roots) (r : AtRoot z) (I : Finset (Fin 3)) {t : ℝ} (ht : t ≠ 0)
    {U : Set ℝ} (hU : IsOpen U) (h0 : 0 ∈ U) (hI : ∀ i ∈ I, finitePos z i ∈ U) :
    ∀ᶠ c in 𝓝 (0:Changes), ∀ x : Direction, x ≠ 0 → form (base z.x0 + c.1) x = 0 →
      GoodPair z.x0 (assign z.x0 (finitePos z) (mask I t)) U c x := by
  let p := assign z.x0 (finitePos z) (mask I t)
  let S := Metric.sphere (0:Direction) 1
  let N := {q : Changes × Direction | form (base z.x0 + q.1.1) q.2 ≠ 0} ∪
    {q | GoodPair z.x0 p U q.1 q.2}
  have hn : IsOpen N := by
    apply IsOpen.union _ (good_open _ _ hU)
    exact isOpen_ne_fun (by unfold form; fun_prop) continuous_const
  have hp : ({0} : Set Changes) ×ˢ S ⊆ N := by
    rintro ⟨c,x⟩ ⟨hc,hx⟩
    have e : c = 0 := hc
    subst c
    have hnot : x ≠ 0 := by
      intro ex
      simp [S,ex] at hx
    by_cases h : form (base z.x0) x = 0
    · exact Or.inr (good_base z r I ht h0 hI hnot h)
    · left
      change form (base z.x0 + (0:Changes).1) x ≠ 0
      simpa using h
  obtain ⟨A,B,hA,_,ha,hb,hN⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hn hp
  filter_upwards [hA.mem_nhds (ha (mem_singleton (0:Changes)))] with c hc
  intro x hx h
  have nz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let a := ‖x‖⁻¹
  have hs : a • x ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    simp [a, nz]
  have inside := hN (show (c,a • x) ∈ A ×ˢ B from ⟨hc,hb hs⟩)
  apply good_scale (inv_ne_zero nz)
  refine inside.resolve_left ?_
  change ¬form (base z.x0 + c.1) (a • x) ≠ 0
  rw [form_scale, h, mul_zero]
  exact not_not.mpr rfl

#print axioms all_positions
end
end StructureCompetition.Physical45.CompensationRoots.Selection
