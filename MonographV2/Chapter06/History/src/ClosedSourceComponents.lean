import ComponentEnds
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
theorem closed_tested_source_component {L : Set Data} (hL : IsClosed L) {h : Upper} {b η : ℝ} (hη : 0≤η)
    (hno : ∀ k s, enc k s ∈ L → present k s → s.a=0 → upperSq h k≤η^2 → ¬ |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k)) {C : Set ((L ∩ nonhorizontal h η : Set Data))} (hC : IsClosed C) :
    IsClosed (⋃ t∈C, testedInterval h b η t.val) := by
  apply IsSeqClosed.isClosed
  intro xs x hm hlim
  have hw : ∀ n, ∃ t : (L ∩ nonhorizontal h η : Set Data), t∈C ∧ xs n∈testedInterval h b η t.val :=
    fun n => by obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hm n); exact ⟨t,ht,hx⟩
  choose ts hc hx using hw
  obtain ⟨R,hR⟩ := ((continuous_abs.tendsto x).comp hlim).bddAbove_range
  let M := ‖h‖+η+R+|b|+1
  have ht (n : ℕ) : ((ts n).val,xs n) ∈ rawTest h b η := raw_of_interval (ts n).property.2 (hx n)
  have hball (n : ℕ) : (ts n).val ∈ closedBall (0:Data) M := by
    rw [mem_closedBall,dist_zero_right]
    exact tested_norm_bound hη (hR ⟨n,rfl⟩) (ht n)
  obtain ⟨d,_,φ,hφ,hseq⟩ := (isCompact_closedBall (0:Data) M).tendsto_subseq hball
  have hxs := hlim.comp hφ.tendsto_atTop
  obtain ⟨s,he,hp,hup,hit⟩ := limit_test (hseq.prodMk_nhds hxs) (fun n=>ht (φ n))
  have hLd : d∈L := hL.mem_of_tendsto hseq (Eventually.of_forall fun n => (ts (φ n)).property.1)
  have hsa : s.a≠0 := by
    intro hzero
    exact hno _ _ (he ▸ hLd) hp hzero hup (by simpa only [intervalTest,ite_eq_left hzero] using hit)
  have ha : s.a=d.2.1 := congrArg (fun w:Data => w.2.1) he
  have hd : d∈nonhorizontal h η := ⟨(mem_actualLines d).mpr ⟨s,he,hp⟩,hup,ha ▸ hsa⟩
  let t : (L ∩ nonhorizontal h η : Set Data) := ⟨d,hLd,hd⟩
  have hc' : t∈C := hC.mem_of_tendsto (tendsto_subtype_rng.mpr hseq) (Eventually.of_forall fun n => hc (φ n))
  apply mem_iUnion₂.mpr
  refine ⟨t,hc',?_⟩
  change x∈testedInterval h b η d
  rw [←he]
  exact (test_iff_interval h d.1 b η x s hsa).mp hit

/-- The output of each individual parameter component is genuinely a closed
interval (possibly a ray or the real axis). A finite number of components is
not an assumption for this assertion. -/
theorem source_component_is_closed_interval {L : Set Data} (hL : IsClosed L)
    (h : Upper) (b η : ℝ) (hη : 0≤η)
    (hno : ∀ k s, enc k s ∈ L → present k s → s.a=0 → upperSq h k≤η^2 → ¬ |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k))
    (z : (L ∩ nonhorizontal h η : Set Data)) :
    let I := ⋃ t∈connectedComponent z, testedInterval h b η t.val
    IsClosed I ∧ I.OrdConnected := by
  constructor
  · exact closed_tested_source_component hL hη hno isClosed_connectedComponent
  · let T := (L ∩ nonhorizontal h η : Set Data)
    let S : Set Data := Subtype.val '' connectedComponent z
    have hS : IsPreconnected S := isPreconnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn
    have hp (t:Data) (ht:t∈S) : t.2.1≠0 := by obtain ⟨u,_,rfl⟩ := ht; exact u.property.2.2.2
    have e : (⋃ t∈connectedComponent z, testedInterval h b η t.val) = ⋃ t∈S, testedInterval h b η t := by
      ext x
      constructor
      · intro hx;obtain ⟨t,ht,hi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨t.val,mem_image_of_mem Subtype.val ht,hi⟩
      · intro hx;obtain ⟨t,⟨u,hu,rfl⟩,hi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨u,hu,hi⟩
    rw [e]
    exact interval_of_component hS hp h b η
#print axioms source_component_is_closed_interval
end
end MF25.ChapterSix.HistoryJets.Oriented
