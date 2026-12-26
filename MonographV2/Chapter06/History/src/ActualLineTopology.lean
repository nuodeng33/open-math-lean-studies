import MovingLineTolerance
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
abbrev Data := Upper × ℝ × ℝ × ℝ
def enc (h : Upper) (s : NormalLine) : Data := (h,s.a,s.b,s.c)
def rawfoot (t : Data) (v : Pt) : Pt :=
  let d := t.2.1*v.1+t.2.2.1*v.2-t.2.2.2
  (v.1-d*t.2.1,v.2-d*t.2.2.1)
theorem continuous_atPlane_joint : Continuous (fun v : Upper × Pt => atPlane v.1 v.2) := by
  have hb : Continuous (fun v : Upper × Pt => baseAt v.1 v.2.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 51 => ℝ)).comp
    apply continuous_pi
    intro i
    by_cases hi : i.val<50
    · simp only [hi, ↓reduceDIte]
      exact (continuous_apply (⟨i.val,hi⟩:Fin 50)).comp continuous_fst
    · simp only [hi, ↓reduceDIte]
      exact continuous_snd.comp continuous_snd
  exact (WithLp.prod_continuous_toLp 2 Base ℝ).comp (hb.prodMk (continuous_fst.comp continuous_snd))
def actualLines : Set Data := {t | t.2.1^2+t.2.2.1^2=1} ∩
    ⋂ w : Pt, {t | atPlane t.1 (rawfoot t w) ∈ closure rawTilted}
theorem actualLines_closed : IsClosed actualLines := by
  apply IsClosed.inter
  · apply isClosed_eq <;> fun_prop
  · apply isClosed_iInter
    intro w
    apply isClosed_closure.preimage
    exact continuous_atPlane_joint.comp (show Continuous (fun t : Data => (t.1, rawfoot t w)) by unfold rawfoot; fun_prop)
theorem mem_actualLines (t : Data) :
    t ∈ actualLines ↔ ∃ s : NormalLine, enc t.1 s=t ∧ present t.1 s := by
  rcases t with ⟨h,p,q,c⟩
  constructor
  · rintro ⟨hn,hf⟩
    let s : NormalLine := ⟨p,q,c,hn⟩
    refine ⟨s,rfl,?_⟩
    intro w hw
    have hz := mem_iInter.mp hf w
    change atPlane h (w.1-(p*w.1+q*w.2-c)*p,w.2-(p*w.1+q*w.2-c)*q) ∈ closure rawTilted at hz
    change p*w.1+q*w.2=c at hw
    simpa [hw,tiltSlice] using hz
  · rintro ⟨⟨p',q',c',hn⟩,eq,hp⟩
    cases eq
    refine ⟨hn, mem_iInter.mpr fun w => ?_⟩
    exact hp _ (foot_mem _ w)
def rawTest (h : Upper) (b η : ℝ) : Set (Data × ℝ) :=
  Prod.fst ⁻¹' actualLines ∩ {v | upperSq h v.1.1 +
    (v.1.2.1*v.2+v.1.2.2.1*b-v.1.2.2.2)^2 ≤ η^2}
theorem rawTest_closed (h : Upper) (b η : ℝ) :
    IsClosed (rawTest h b η) := by
  apply (actualLines_closed.preimage continuous_fst).inter
  apply isClosed_le _ continuous_const
  unfold upperSq
  fun_prop
/-- In particular a bounded-output subsequence whose line data converge does not
lose its program: a limit with zero first normal coefficient is a genuine
horizontal success, not a spurious open endpoint. -/
theorem limit_test {h : Upper} {b η : ℝ} 
    {pts : ℕ → Data × ℝ} {t : Data} {x : ℝ}
    (hx : Tendsto pts atTop (𝓝 (t,x))) (hm : ∀ n, pts n ∈ rawTest h b η) :
    ∃ s : NormalLine, enc t.1 s=t ∧ present t.1 s ∧ upperSq h t.1 ≤ η^2 ∧
      intervalTest s x b (Real.sqrt (η^2-upperSq h t.1)) := by
  have hz := (rawTest_closed h b η).mem_of_tendsto hx (Filter.Eventually.of_forall hm)
  obtain ⟨s,he,hp⟩ := (mem_actualLines t).mp hz.1
  have he' : s.a=t.2.1 := congrArg (fun v:Data => v.2.1) he
  have he'' : s.b=t.2.2.1 := congrArg (fun v:Data => v.2.2.1) he
  have he''' : s.c=t.2.2.2 := congrArg (fun v:Data => v.2.2.2) he
  have hh : upperSq h t.1 + (s.a*x+s.b*b-s.c)^2 ≤ η^2 := by
    rw [he',he'',he''']; exact hz.2
  have hu : upperSq h t.1 ≤ η^2 := by linarith only [hh,sq_nonneg (s.a*x+s.b*b-s.c)]
  refine ⟨s,he,hp,hu,(interval_iff ..).mpr ?_⟩
  apply (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hu)).mpr
  unfold errLine; dsimp; rw [sq_abs]; linarith only [hh]
def center (b : ℝ) (t : Data) : ℝ := (t.2.2.2-t.2.2.1*b)/t.2.1
def halfWidth (h : Upper) (η : ℝ) (t : Data) : ℝ :=
  Real.sqrt (η^2-upperSq h t.1)/|t.2.1|
def testedInterval (h : Upper) (b η : ℝ) (t : Data) : Set ℝ :=
  Icc (center b t-halfWidth h η t) (center b t+halfWidth h η t)
theorem test_iff_interval (h k : Upper) (b η x : ℝ) (s : NormalLine) (hs : s.a ≠ 0) :
    intervalTest s x b (Real.sqrt (η^2-upperSq h k)) ↔ x ∈ testedInterval h b η (enc k s) := by
  simp only [intervalTest,ite_eq_right hs]; rfl
/-- On every connected set of genuine nonhorizontal parameters this is an
interval, not a collection of gaps. Finite endpoint inclusion is a separate claim. -/
theorem interval_of_component {S : Set Data} (hS : IsPreconnected S)
    (hp : ∀ t∈S, t.2.1 ≠ 0) (h : Upper) (b η : ℝ) :
    (⋃ t∈S, testedInterval h b η t).OrdConnected := by
  let U := ⋃ t∈S, testedInterval h b η t
  have cw (t : Data) : 0 ≤ halfWidth h η t :=
    div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hc (t : Data) : center b t ∈ testedInterval h b η t :=
    ⟨sub_le_self _ (cw t),le_add_of_nonneg_right (cw t)⟩
  have hi (t : Data) (ht:t∈S) : testedInterval h b η t ⊆ U :=
    subset_iUnion_of_subset t (subset_iUnion_of_subset ht Subset.rfl)
  have K : IsPreconnected (center b '' S) := by
    apply hS.image
    unfold center
    exact (by fun_prop : Continuous fun t : Data => t.2.2.2-t.2.2.1*b).continuousOn.div
      (by fun_prop : Continuous fun t : Data => t.2.1).continuousOn hp
  have sub : center b '' S ⊆ U := by
    rintro x ⟨t,ht,rfl⟩; exact hi _ ht (hc _)
  apply isPreconnected_iff_ordConnected.mp
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp hx
  obtain ⟨v,hv,hyv⟩ := mem_iUnion₂.mp hy
  refine ⟨(testedInterval h b η t ∪ center b '' S) ∪ testedInterval h b η v,
    union_subset (union_subset (hi _ ht) sub) (hi _ hv), Or.inl (Or.inl hxt),Or.inr hyv,?_⟩
  exact ((isPreconnected_Icc.union' ⟨center b t,hc t,mem_image_of_mem _ ht⟩ K).union'
    ⟨center b v, Or.inr (mem_image_of_mem _ hv),hc v⟩ isPreconnected_Icc)
#print axioms limit_test
#print axioms interval_of_component
end
end MF25.ChapterSix.HistoryJets.Oriented
