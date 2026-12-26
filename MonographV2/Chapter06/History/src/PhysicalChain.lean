import PhysicalUniform
import IntervalChain
import BoxExtremum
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
