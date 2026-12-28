module
public import QuarticCompetition
public import Hist56.JointLines
public import Hist56.PhysicalCover

@[expose] public section

-- IntervalChain.lean
section
/-! The actual interval graph argument of QUARTIC-COMPETITION §3 after a finite
closed-interval decomposition is given. Left/right ends are unbounded sets,
not artificial finite truncations. -/
namespace MF25.ChapterSix.Quartic
open Set
noncomputable section
variable {ι : Type*}
def chain (I : ι → Set ℝ) (i j : ι) :=
  Relation.ReflTransGen (fun a b => (I a ∩ I b).Nonempty) i j
def tailPath (I : ι → Set ℝ) := ∃ i j, ¬BddBelow (I i) ∧ ¬BddAbove (I j) ∧ chain I i j
private theorem left_or_right {I : Set ℝ} (hI : I.OrdConnected) {x:ℝ} (hx : x∉I) :
    I ⊆ Iio x ∨ I ⊆ Ioi x := by
  by_cases h : I ⊆ Iio x
  · exact Or.inl h
  · obtain ⟨b,hb,hbx⟩ := Set.not_subset.mp h
    have hxb : x≤b := le_of_not_gt hbx
    right;intro a ha
    by_contra ea
    exact hx (hI.out ha hb ⟨le_of_not_gt ea,hxb⟩)
private theorem exists_below {I : ι → Set ℝ} [Finite ι] (hc : (⋃ i,I i)=univ) :
    ∃ i, ¬BddBelow (I i) := by
  by_contra! hh
  have h := (finite_univ.bddBelow_biUnion (S:=I)).2 (fun i _=>hh i)
  rw [biUnion_univ,hc] at h
  exact not_bddBelow_univ h
private theorem exists_above {I : ι → Set ℝ} [Finite ι] (hc : (⋃ i,I i)=univ) :
    ∃ i, ¬BddAbove (I i) := by
  by_contra! hh
  have h := (finite_univ.bddAbove_biUnion (S:=I)).2 (fun i _=>hh i)
  rw [biUnion_univ,hc] at h
  exact not_bddAbove_univ h
theorem finite_interval_chain [Finite ι] (I : ι → Set ℝ) (hc : ∀i, IsClosed (I i))
    (hv : ∀i, (I i).OrdConnected) : (⋃i,I i)=univ ↔ tailPath I := by
  constructor
  · intro cover
    obtain ⟨i,hi⟩ := exists_below cover
    obtain ⟨j,hj⟩ := exists_above cover
    refine ⟨i,j,hi,hj,?_⟩
    by_contra fail
    let S := {k | chain I i k}
    let U := ⋃k∈S, I k
    let V := ⋃k∈Sᶜ, I k
    have split : U ∪ V = univ := (iSup_split I (·∈S)).symm.trans cover
    have hn (k : ι) (h : ¬BddBelow (I k)) : (I k).Nonempty := by
      obtain ⟨y,hy,_⟩ := not_bddBelow_iff.mp h 0;exact ⟨y,hy⟩
    obtain ⟨a,ha⟩ := hn i hi
    obtain ⟨b,hb,_⟩ := not_bddAbove_iff.mp hj 0
    have hu : IsClosed U := (Set.toFinite S).isClosed_biUnion (fun k _=>hc k)
    have hv' : IsClosed V := (Set.toFinite Sᶜ).isClosed_biUnion (fun k _=>hc k)
    have hu' : a∈U := mem_iUnion₂_of_mem (show i∈S from Relation.ReflTransGen.refl) ha
    have hv'' : b∈V := mem_iUnion₂_of_mem (show j∈Sᶜ from fail) hb
    obtain ⟨w,_,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ : IsPreconnected (univ : Set ℝ)) U V hu hv' split.ge
      ⟨a,mem_univ a,hu'⟩ ⟨b,mem_univ b,hv''⟩
    obtain ⟨k,hk,hwk⟩ := mem_iUnion₂.mp hw₁
    obtain ⟨m,hm,hwm⟩ := mem_iUnion₂.mp hw₂
    exact hm (hk.tail ⟨w,hwk,hwm⟩)
  · rintro ⟨i,j,hi,hj,path⟩
    apply eq_univ_of_forall;intro x
    by_contra miss
    have hx k : x∉I k := fun h=>miss (mem_iUnion_of_mem k h)
    have left : I i ⊆ Iio x := (left_or_right (hv i) (hx i)).resolve_right (fun h=>hi ⟨x,fun _ hy=>(h hy).le⟩)
    have step {a b : ι} (edge : (I a ∩ I b).Nonempty) (ha:I a⊆Iio x) : I b⊆Iio x := by
      obtain ⟨y,hya,hyb⟩ := edge
      exact (left_or_right (hv b) (hx b)).resolve_right (fun h=>(not_lt_of_ge (show y≤x from (ha hya).le)) (show x<y from h hyb))
    have last : I j⊆Iio x := by
      clear hj
      induction path with
      | refl => exact left
      | tail _ edge ih => exact step edge ih
    exact hj ⟨x, fun _ hy=>(last hy).le⟩
/-- With both exterior tails present, failure of coverage gives two nonempty
families with a strict positive gap between their true upper/lower extremal ends.
Every original interval lies entirely on its assigned side. -/
theorem finite_interval_gap [Finite ι] (I : ι → Set ℝ) (hc : ∀i, IsClosed (I i))
    (hv : ∀i, (I i).OrdConnected) (lo : ∃ i, ¬BddBelow (I i)) (hi : ∃ i, ¬BddAbove (I i))
    (miss : ¬tailPath I) :
    ∃ S : Set ι, (⋃i∈S,I i).Nonempty ∧ (⋃i∈Sᶜ,I i).Nonempty ∧
      BddAbove (⋃i∈S,I i) ∧ BddBelow (⋃i∈Sᶜ,I i) ∧
      sSup (⋃i∈S,I i) < sInf (⋃i∈Sᶜ,I i) := by
  have hu := mt (finite_interval_chain I hc hv).mp miss
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
  let S := {i | I i ⊆ Iio x}
  let L := ⋃i∈S,I i
  let R := ⋃i∈Sᶜ,I i
  have avoid i : x∉I i := fun he=>hx (mem_iUnion_of_mem i he)
  have rhs {i : ι} (he:i∈Sᶜ) : I i ⊆ Ioi x := (left_or_right (hv i) (avoid i)).resolve_left he
  have hl : L⊆Iio x := by intro y hy; obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp hy; exact hi hy
  have hr : R⊆Ioi x := by intro y hy; obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp hy; exact rhs hi hy
  obtain ⟨a,ha⟩ := lo;obtain ⟨b,hb⟩ := hi
  have haS : a∈S := (left_or_right (hv a) (avoid a)).resolve_right (fun h=>ha ⟨x,fun _ hy=>(h hy).le⟩)
  have hbS : b∈Sᶜ := fun he=>hb ⟨x,fun _ hy=>(he hy).le⟩
  obtain ⟨y,hy,_⟩ := not_bddBelow_iff.mp ha 0
  obtain ⟨z,hz,_⟩ := not_bddAbove_iff.mp hb 0
  have ln : L.Nonempty := ⟨y,mem_iUnion₂_of_mem haS hy⟩
  have rn : R.Nonempty := ⟨z,mem_iUnion₂_of_mem hbS hz⟩
  have lb : BddAbove L := ⟨x,fun _ h=>(hl h).le⟩
  have rb : BddBelow R := ⟨x,fun _ h=>(hr h).le⟩
  have lcl : IsClosed L := (Set.toFinite S).isClosed_biUnion (fun i _=>hc i)
  have rcl : IsClosed R := (Set.toFinite Sᶜ).isClosed_biUnion (fun i _=>hc i)
  exact ⟨S,ln,rn,lb,rb,lt_trans (hl (lcl.csSup_mem ln lb)) (hr (rcl.csInf_mem rn rb))⟩
#print axioms finite_interval_chain
#print axioms finite_interval_gap
end
end MF25.ChapterSix.Quartic
end

-- BoxExtremum.lean
section
/-! QUARTIC-COMPETITION §1 real 51-dimensional base, Euclidean metric, true normalized
32-history closures. This is the actual extremum J, not the comparison with E_8. -/
namespace MF25.ChapterSix.HistoryJets
open Set Metric MF25.ChapterSix.Quartic
noncomputable section
def eL56 (x : Base) : ℝ := ⨆ a : ℝ, infDist (pair x a) (closure rawTilted)
def eH56 (x : Base) : ℝ := infDist x (closure horizontalBases)
def unitBox56 : Set Base := WithLp.toLp 2 '' {x : Fin 51 → ℝ | ∀ i, x i ∈ Icc (-1) 1}
theorem mem_unitBox56 (x : Base) : x ∈ unitBox56 ↔ ∀ i, x i ∈ Icc (-1) 1 := by
  constructor
  · rintro ⟨v,h,rfl⟩; exact h
  · intro h; exact ⟨WithLp.ofLp x,h,rfl⟩
theorem compact_unitBox56 : IsCompact unitBox56 :=
  (isCompact_pi_infinite (fun _ : Fin 51 => isCompact_Icc (α:=ℝ) (a:=-1) (b:=1))).image
    (PiLp.continuous_toLp 2 (fun _:Fin 51=>ℝ))
theorem eL56_bounded (x : Base) :
    BddAbove (range (fun a : ℝ => infDist (pair x a) (closure rawTilted))) := by
  refine ⟨dist x zeroHigh,?_⟩
  rintro _ ⟨a,rfl⟩; rw [← dist_same_height x zeroHigh a]
  exact infDist_le_dist_of_mem (subset_closure (tilted_anchor a))
theorem eL56_lipschitz : LipschitzWith 1 eL56 := by
  apply LipschitzWith.of_le_add
  intro x y
  apply ciSup_le
  intro a
  calc infDist (pair x a) (closure rawTilted)
       ≤ infDist (pair y a) (closure rawTilted) + dist (pair x a) (pair y a) :=
           infDist_le_infDist_add_dist
    _ ≤ eL56 y + dist x y := by
          rw [dist_same_height];exact add_le_add_left (le_ciSup (eL56_bounded y) a) _
theorem eH56_lipschitz : LipschitzWith 1 eH56 := lipschitz_infDist_pt _
theorem actual_J56_attained :
    ∃ x ∈ unitBox56, IsGreatest ((fun z=>min (eH56 z) (eL56 z)) '' unitBox56)
       (⨆ a : ℝ, infDist (pair x a) jointBoundary56) := by
  obtain ⟨x,hx,hm⟩ := compact_unitBox56.exists_isMaxOn
    (show unitBox56.Nonempty from ⟨0,(mem_unitBox56 _).2 (by intro i; change (-1:ℝ)≤0 ∧ (0:ℝ)≤1; norm_num)⟩)
    ((eH56_lipschitz.continuous.min eL56_lipschitz.continuous).continuousOn)
  refine ⟨x,hx,?_⟩
  rw [normalized_degree56_error]
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩; exact hm hy
/-- Sharp common compact-interval reduction once an actual exterior cover of width R is provided.
This analytic lemma does not assert the algebraic LOW-PLANE-56 exterior cover. -/
theorem eL56_attained_of_exterior {S : Set Base} {R:ℝ} (hR : 0≤R)
    (hext : ∀ x ∈ S, ∀ a : ℝ, R < |a| → pair x a ∈ closure rawTilted) :
    ∀ x ∈ S, ∃ a ∈ Icc (-R) R, infDist (pair x a) (closure rawTilted) = eL56 x := by
  intro x hx
  let f := fun a : ℝ=>infDist (pair x a) (closure rawTilted)
  have hc : Continuous f := by
    apply (lipschitz_infDist_pt _).continuous.comp
    exact (WithLp.prod_continuous_toLp 2 Base ℝ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-R) R).Nonempty from ⟨0,by constructor <;> linarith⟩) hc.continuousOn
  refine ⟨a,ha,le_antisymm (le_ciSup (eL56_bounded x) a) (ciSup_le fun b => ?_)⟩
  by_cases hb : b ∈ Icc (-R) R
  · exact hm hb
  · have hout : R < |b| := lt_of_not_ge (fun hh => hb (abs_le.mp hh))
    exact (infDist_le_dist_of_mem (hext x hx b hout)).trans (by simpa using (infDist_nonneg : 0 ≤ f a))
#print axioms eL56_lipschitz
#print axioms eH56_lipschitz
#print axioms actual_J56_attained
#print axioms eL56_attained_of_exterior
end
end MF25.ChapterSix.HistoryJets
end

-- PhysicalChain.lean
section
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Metric MF25.ChapterSix.Quartic
noncomputable section
abbrev Eligible (h:Upper) (η:ℝ) := (sourceNormals ∩ nonhorizontal h η : Set Data)
def sourceHorizontal (h:Upper) (b η:ℝ) := ∃ k s,enc k s∈sourceNormals ∧ s.a=0 ∧
  upperSq h k≤η^2 ∧ |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k)
def vertexInterval (h:Upper) (b η:ℝ) (c:ConnectedComponents (Eligible h η)) : Set ℝ :=
  ⋃ t∈connectedComponent (Quotient.out c : Eligible h η), testedInterval h b η t.val
theorem component_intervals_iff (h:Upper) (a b η:ℝ) (hη:0≤η) :
  infDist (atPlane h (a,b)) (closure rawTilted)≤η ↔
  sourceHorizontal h b η ∨ a∈⋃ c, vertexInterval h b η c := by
  rw [source_test_tolerance h a b η hη]
  constructor
  · rintro ⟨k,s,hs,hu,hx⟩
    by_cases ho:s.a=0
    · left;exact ⟨k,s,hs,ho,hu,by simpa [intervalTest,ho] using hx⟩
    · let t:Eligible h η := ⟨enc k s,hs,sourceNormals_subset hs,hu,ho⟩
      let c := ConnectedComponents.mk t
      have he : ConnectedComponents.mk (Quotient.out c : Eligible h η)=ConnectedComponents.mk t := Quotient.out_eq _
      right;apply mem_iUnion_of_mem c
      apply mem_iUnion₂_of_mem (ConnectedComponents.coe_eq_coe'.mp he.symm)
      exact (test_iff_interval h k b η a s ho).mp hx
  · rintro (hor|hx)
    · obtain ⟨k,s,hs,ho,hu,hh⟩:=hor
      exact ⟨k,s,hs,hu,by simpa [intervalTest,ho] using hh⟩
    · obtain ⟨c,hc⟩:=mem_iUnion.mp hx
      obtain ⟨t,_,hxt⟩:=mem_iUnion₂.mp hc
      obtain ⟨s,eq,_⟩:=(mem_actualLines t.val).mp t.2.2.1
      have ho:s.a≠0 := by
        have he:s.a=t.val.2.1:=congrArg (fun d:Data=>d.2.1) eq
        exact fun e=>t.2.2.2.2 (he.symm.trans e)
      refine ⟨t.val.1,s,by rw [eq];exact t.2.1,t.2.2.2.1,(test_iff_interval h t.val.1 b η a s ho).mpr ?_⟩
      rw [eq];exact hxt
theorem source_threshold_graph (h:Upper) (b η:ℝ) (hη:0≤η) :
  eL56 (baseAt h b)≤η ↔ sourceHorizontal h b η ∨ tailPath (vertexInterval h b η) := by
  by_cases hh:sourceHorizontal h b η
  · simp only [hh,true_or,iff_true];apply ciSup_le
    intro a;exact (component_intervals_iff h a b η hη).mpr (Or.inl hh)
  simp only [hh,false_or]
  obtain ⟨_,hu⟩:=source_uniform_finite
  let _ := (hu h η).1
  have hi (c: ConnectedComponents (Eligible h η)) : IsClosed (vertexInterval h b η c) ∧
      (vertexInterval h b η c).OrdConnected := source_interval_components h b η hη hh (Quotient.out c)
  rw [←finite_interval_chain _ (fun c=>(hi c).1) (fun c=>(hi c).2)]
  constructor
  · intro he;apply eq_univ_of_forall;intro a
    exact ((component_intervals_iff h a b η hη).mp ((le_ciSup (eL56_bounded _) a).trans he)).resolve_left hh
  · intro hw;apply ciSup_le;intro a
    exact (component_intervals_iff h a b η hη).mpr (Or.inr (hw ▸ mem_univ a))
#print axioms source_threshold_graph
end
end MF25.ChapterSix.HistoryJets.Oriented
end
