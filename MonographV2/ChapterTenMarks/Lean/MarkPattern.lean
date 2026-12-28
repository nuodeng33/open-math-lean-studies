import MarkOpen
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
open Classical
theorem small_nonzero {P:ℝ→Prop}(h:∀ᶠ t in 𝓝 (0:ℝ),P t):∃ t:ℝ,0<t ∧ P t:=by
  have hs:∀ᶠ t in 𝓝[>] (0:ℝ),P t:=h.filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (ht.and hs).exists
theorem sample_mark_line (F:Fin 7→Raw45→ℝ) (v:Fin 5→Fin 7)
    (x:Raw45)(U:Set Raw45)(hu:U∈𝓝 x)
    (hop:Filter.map (markMap F v) (𝓝 x) = 𝓝 (markMap F v x))
    (d:Mark5):
    ∃ t:ℝ,0<t ∧ ∃ w∈U,markMap F v w=markMap F v x+t • d :=by
  have hmem:=Filter.image_mem_map (m:=markMap F v) hu
  rw [hop] at hmem
  have hc:ContinuousAt (fun t:ℝ=>markMap F v x+t • d) 0:=by fun_prop
  have hh:∀ᶠ t in 𝓝 (0:ℝ),markMap F v x+t • d ∈ markMap F v '' U:=by
    apply hc.eventually
    change markMap F v '' U ∈ 𝓝 (markMap F v x + (0:ℝ) • d)
    simpa only [zero_smul,add_zero] using hmem
  exact small_nonzero hh
theorem realize_mark_pattern (F:Fin 7→Raw45→ℝ)(S:Finset (Fin 7))(hs:S.card≤4)
    (hz:∀ i,F i baseR=0)(ha:∀ i,AnalyticAt ℝ (F i) baseR)
    (hop:∀ v:Fin 5→Fin 7,StrictMono v→∀ᶠ x in 𝓝 baseR,
      Filter.map (markMap F v) (𝓝 x)=𝓝 (markMap F v x))
    (five:∀ᶠ x in 𝓝 baseR, ∀ v:Fin 5→Fin 7, StrictMono v →
      (∀ j,F (v j) x=0)→∀ i,F i x=0)
    (U:Set Raw45)(hu:U∈𝓝 baseR):
    ∃ x∈U,∀ i,F i x=0 ↔ i∈S :=by
  obtain ⟨A,sa,_,ac⟩:= Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hs (by decide : 4≤(Finset.univ:Finset (Fin 7)).card)
  obtain ⟨T,at',_,tc⟩:= Finset.exists_subsuperset_card_eq (Finset.subset_univ A) (by omega: A.card≤5) (by decide : 5≤(Finset.univ:Finset (Fin 7)).card)
  let v:=T.orderEmbOfFin tc
  have vi(i:Fin 7)(ii:i∈T):∃ j,v j=i:=by
    change i∈Set.range (T.orderEmbOfFin tc)
    simpa only [Finset.range_orderEmbOfFin,Finset.mem_coe] using ii
  obtain ⟨k,kt,ka⟩:∃ k∈T,k∉A:=by
    by_contra! h
    have sub:T ⊆A:=h
    have :=Finset.card_le_card sub
    omega
  let B:=interior U ∩ {x| (∀ z:Fin 5→Fin 7,StrictMono z→(∀ j,F (z j) x=0)→∀ i,F i x=0) ∧
    Filter.map (markMap F v) (𝓝 x)=𝓝 (markMap F v x) ∧ ∀ i,ContinuousAt (F i) x}
  have bb:B∈𝓝 baseR:=by
    apply inter_mem (interior_mem_nhds.mpr hu)
    exact five.and ((hop v v.strictMono).and (eventually_all.mpr fun i=>(ha i).eventually_analyticAt.mono (fun _ h=>h.continuousAt)))
  let d:Mark5:=fun j=>if v j∈A then 0 else 1
  obtain ⟨t,ht,w,wb,eq⟩:=sample_mark_line F v baseR B bb (hop v v.strictMono).self_of_nhds d
  have wval(j:Fin 5):F (v j) w=t*d j:=by
    simpa only [markMap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,zero_add] using congrFun eq j
  have wA(i:Fin 7)(ia:i∈A):F i w=0:=by
    obtain ⟨j,rfl⟩:=vi _ (at' ia)
    simp[wval j,d,ia]
  have wk:F k w≠0:=by
    obtain ⟨j,rfl⟩:=vi _ kt
    rw[wval];simp[d,ka,ht.ne']
  have outside(i:Fin 7)(ni:i∉A):F i w≠0:=by
    intro zi
    let L:=insert i A
    have lc:L.card=5:=by simp [L,ni,ac]
    apply wk
    apply wb.2.1 (L.orderEmbOfFin lc) (L.orderEmbOfFin lc).strictMono _ k
    intro j
    have mem := Finset.orderEmbOfFin_mem L lc j
    change L.orderEmbOfFin lc j∈ insert i A at mem
    rcases Finset.mem_insert.mp mem with he|ha
    · rw[he];exact zi
    · exact wA _ ha
  let C:=U ∩ {x|∀ i,i∉A→F i x≠0}
  have cw:C∈𝓝 w:=by
    apply inter_mem (mem_interior_iff_mem_nhds.mp wb.1)
    apply eventually_all.mpr
    intro i
    by_cases ia:i∈A
    · exact .of_forall (fun _ hn=>(hn ia).elim)
    · exact ((wb.2.2.2 i).eventually (isOpen_ne.mem_nhds (outside i ia))).mono fun _ h _=>h
  let e:Mark5:=fun j=>if v j∈S then 0 else 1
  obtain ⟨t',ht',x,xc,eq'⟩:=sample_mark_line F v w C cw wb.2.2.1 e
  refine ⟨x,xc.1,?_⟩
  intro i
  by_cases ia:i∈A
  · obtain ⟨j,rfl⟩:=vi _ (at' ia)
    have tmp:=congrFun eq' j
    change F (v j) x=F (v j) w+t'*e j at tmp
    rw [wA _ ia,zero_add] at tmp
    by_cases js:v j∈S
    · simp [e,js] at tmp
      exact ⟨fun _=>js,fun _=>tmp⟩
    · simp [e,js] at tmp
      exact ⟨fun z=>(ht'.ne' (tmp.symm.trans z)).elim,fun hn=>(js hn).elim⟩
  · exact ⟨fun h=>(xc.2 i ia h).elim,fun s=>(ia (sa s)).elim⟩
#print axioms realize_mark_pattern
end
end Chapter10.WeakJacobian.Paper.Pert
