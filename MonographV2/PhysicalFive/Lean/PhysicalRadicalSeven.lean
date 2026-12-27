import StructureCompetition.Transition45.Transition

/-! Recover the analytic mixed charts without losing the common wall,
the multipliers of the four prescribed normals, or the seven branches. -/
namespace StructureCompetition.Transition45
open Filter Topology Set Asymptotics
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

section
variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]
    {p : P} {a : X} {F : P × X → Y} {G : Set (P × X)}
    {α β : X →L[ℝ] ℝ} {y : Site → X} {N : Fin 4 → P → ℝ}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem MixedTest.branches_radical {n : P → ℝ} (h : MixedTest F p a n) :
    ∃ (w : P → ℝ) (b : Bool → P → X) (d : ℝ), Sheets F p a w b ∧ d ≠ 0 ∧
      (∀ q, fderiv ℝ w p q = d * n q) ∧
      ∃ R : P × ℝ → X, AnalyticAt ℝ R (p,0) ∧ R (p,0) = a ∧
        ∀ i q, b i q = R (q,radical i (w q)) := by
  obtain ⟨A,B,k,L,hk,row⟩ := h
  obtain ⟨v,c,d,u,t,hv,hb,ok,hs⟩ := hk.classify
  let R : P × ℝ → X := fun z => A.symm (v (z.1,t z),t z)
  refine ⟨_,_,-d,Sheets.pull (A := A) (B := B) hs,neg_ne_zero.mpr ok.nonzero,
    fun q => (hk.signed_derivative hv hb ok q).trans (congrArg (-d * ·) (row q)),
    R,?_,?_,fun _ _ => rfl⟩
  · have ht := ok.coordinates.inverse
    have he : (p,t (p,0)) = (p,(A a).2) := Prod.ext rfl ok.coordinates.start
    have hz : AnalyticAt ℝ (fun z : P × ℝ => v (z.1,t z)) (p,0) :=
      hv.comp_of_eq (analyticAt_fst.prod ht) he
    exact (A.symm.analyticAt _).comp (hz.prod ht)
  change A.symm (v (p,t (p,0)),t (p,0)) = a
  rw [ok.coordinates.start,hb.start]
  exact A.symm_apply_apply _

theorem SevenTests.assemble_radical (h : SevenTests F G α β p y N) :
    ∃ (W : P → Shape) (b : ∀ i, Tag i → P → X) (d : Shape),
      SevenData F G (discMap α β) p y W b ∧ (∀ i, d i ≠ 0) ∧
      (∀ q i, fderiv ℝ W p q i = d i * N i q) ∧
      ∀ j, ∃ R : P × ℝ → X, AnalyticAt ℝ R (p,0) ∧ R (p,0) = y (mixed j) ∧
        ∀ i q, b (mixed j) i q = R (q,radical i (W q j.succ)) := by
  choose r hr hb using fun i => (h.regular i).inverse
  choose w s d hs ne row rad using fun j => (h.mixed_test j).branches_radical
  let c := r (.inr ())
  let D := discrim α β ∘ c
  let V := fourWalls D w
  have data : SevenData F G (discMap α β) p y V (sevenBranches r s) := by
    refine ⟨h.separate,fun i => ⟨hr i,hb i⟩,h.ordinary_guard,h.contact_guard,?_,?_,?_,
      h.mixed_guard,?_⟩
    · funext q
      simp [V,fourWalls,D,c,discMap,sevenBranches,contactSite]
    · exact discrim_at_zero α β h.double_zero.1 h.double_zero.2
    · exact (discrim_analytic α β _).comp_of_eq analyticAt_snd rfl
    intro j
    have eq : (fun q => V q j.succ) = w j := by funext q; simp [V,fourWalls]
    rw [eq]
    exact hs j
  refine ⟨V,_,Fin.cons (-4) d,data,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num
    simpa using ne j
  · intro q i
    rw [rows_of_wall data.analytic]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [V,fourWalls,Fin.cons_zero] using h.contact_row (hr (.inr ())) (hb (.inr ())) q
    simpa only [V,fourWalls,Fin.cons_succ] using row j q
  intro j
  obtain ⟨R,hR,he,hb'⟩ := rad j
  refine ⟨R,hR,he,fun i q => ?_⟩
  simpa only [V,fourWalls,Fin.cons_succ,mixed,sevenBranches] using hb' i q
end

variable {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : Source X → Y} {G : Set (Source X)} {α β : X →L[ℝ] ℝ}
    {p : Along} {x : Shape} {y : Site → X} {N : Fin 4 → Params → ℝ}
    {m : Source X → M} {k : Source X → ℝ}

theorem SevenTests.transition_radical (h : SevenTests F G α β ((0,p),x) y N)
    (rank : FullRank N) (st : Still N)
    (hm : ∀ z, AnalyticAt ℝ m z) (hk : ∀ z, AnalyticAt ℝ k z)
    {A : Site → Set X} (ha : ∀ i, A i ∈ 𝓝 (y i)) :
    ∃ (W : Params → Shape) (b : Family X) (u : Site → Set X) (S : Params → Shape) (r : ℝ),
      SevenData F G (discMap α β) ((0,p),x) y W b ∧
      (∀ i, IsOpen (u i) ∧ y i ∈ u i ∧ u i ⊆ A i) ∧
      (∀ i j, i ≠ j → Disjoint (u i) (u j)) ∧
      SignedNeighborhood W S (0,p) x r (Window (⋃ i, u i) F G m k W b) ∧
      AnalyticAt ℝ (path S p) 0 ∧
      ((fun τ => path S p τ-x) =O[𝓝 (0:ℝ)] (fun τ => τ^2)) ∧
      (Witnessed r S b m k (0,p) → LocalConclusion (⋃ i, u i) F G m k p W S b r) ∧
      (∃ d : Shape, (∀ i, d i ≠ 0) ∧ ∀ q i, fderiv ℝ W ((0,p),x) q i = d i * N i q) ∧
      ∀ j, ∃ R : Params × ℝ → X, AnalyticAt ℝ R (((0,p),x),0) ∧
        R (((0,p),x),0) = y (mixed j) ∧
        ∀ i q, b (mixed j) i q = R (q,radical i (W q j.succ)) := by
  obtain ⟨W,b,d,data,ne,eq,rad⟩ := h.assemble_radical
  have reg := four_independent (fun i u => N i (0,u)) d ne rank (fun v => eq (0,v))
  have flat : fderiv ℝ W ((0,p),x) ((1,0),0) = 0 := by
    funext i
    rw [eq,st i,mul_zero,Pi.zero_apply]
  obtain ⟨u,S,r,op,sep,ok⟩ := data.window reg hm hk ha
  exact ⟨W,b,u,S,r,data,op,sep,ok,ok.path_analytic,ok.displacement flat,
    ok.simultaneous,⟨d,ne,eq⟩,rad⟩

#print axioms MixedTest.branches_radical
#print axioms SevenTests.assemble_radical
#print axioms SevenTests.transition_radical
end
end StructureCompetition.Transition45
