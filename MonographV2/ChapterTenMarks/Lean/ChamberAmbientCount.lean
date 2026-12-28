import ChamberAmbientTriple
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Finset Module
open Perturbed.Chamber Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section

theorem triple_forces_graph (H : Fin 35 → Target → ℝ) (c : Outside → Target)
    (hH : ∀ t,H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR))
    (hpat : rankPattern (fun t=>targetWallGrad (H t)))
    (hc : c (outsideOf (targetOf baseR))=targetOf baseR)
    (ha : ∀ᶠ z in 𝓝 (outsideOf (targetOf baseR)), AnalyticAt ℝ c z ∧ outsideOf (c z)=z)
    (hzero : ∀ᶠ y in 𝓝 (targetOf baseR), (∀ t,H t (c (outsideOf y))=0) ∧ outsideOf (c (outsideOf y))=outsideOf y) :
    ∀ᶠ y in 𝓝 (targetOf baseR), ∀ a b d:Fin 35,a<b→b<d→eligible a b d→
      (H a y=0 ∧ H b y=0 ∧ H d y=0 ↔ y=c (outsideOf y)) := by
  have ht : Tendsto (fun y=>c (outsideOf y)) (𝓝 (targetOf baseR)) (𝓝 (targetOf baseR)) := by
    have h := ha.self_of_nhds.1.continuousAt.tendsto
    rw [hc] at h
    exact h.comp (outside_analytic _).continuousAt.tendsto
  apply eventually_all.mpr
  intro a
  apply eventually_all.mpr
  intro b
  apply eventually_all.mpr
  intro d
  by_cases ab : a<b
  · by_cases bd : b<d
    · by_cases he : eligible a b d
      · let v : Fin 3→Fin 35 := ![a,b,d]
        have ei : (fun i => targetWallGrad (H (v i))) = ![targetWallGrad (H a),targetWallGrad (H b),targetWallGrad (H d)] := by
          funext i;fin_cases i<;>rfl
        have hi : LinearIndependent ℝ (fun i => targetWallGrad (H (v i))) := by
          rw [ei];exact (hpat.2 a b d ab bd).mpr he
        obtain ⟨U,hU,huniq⟩ := tripleMap_local_unique H v (fun t=>(hH t).2) hi
        filter_upwards [hU,ht.eventually hU,hzero] with y hy hcy hz
        intro _ _ _
        constructor
        · intro h
          apply huniq hy hcy
          apply targetTriple_eq H v _ _ hz.2.symm
          intro i
          rw [hz.1]
          fin_cases i
          · exact h.1
          · exact h.2.1
          · exact h.2.2
        · intro h
          rw [h]
          exact ⟨hz.1 _,hz.1 _,hz.1 _⟩
      · exact Filter.Eventually.of_forall (fun _ _ _ hh => (he hh).elim)
    · exact Filter.Eventually.of_forall (fun _ _ hh => (bd hh).elim)
  · exact Filter.Eventually.of_forall (fun _ hh => (ab hh).elim)

theorem no_cross_wall_any (v : Fin 35 → ℝ)
    (h : ∀ a b c:Fin 35,a<b→b<c→eligible a b c→¬(v a=0 ∧ v b=0 ∧ v c=0))
    (a b c : Fin 35) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : v a=0) (hb : v b=0) (hc : v c=0) :
    (labels3 a∪labels3 b∪labels3 c).card≤4 := by
  let x : Slice3 := fun _ => 1
  have hx : x≠0 := by intro he;have eq:=congrFun he 0;norm_num [x] at eq
  apply wall_unordered (fun t _ => v t) x _ hx a b c hab hac hbc ha hb hc
  intro a b c ab bc he
  exact ⟨fun hz => (h a b c ab bc he hz).elim,fun eq => (hx eq).elim⟩

set_option maxHeartbeats 2000000 in
theorem ambient_actual_counts :
    ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45)
      (c : Outside → Target),
      StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧ (∀ i,AnalyticAt ℝ (u i) baseR) ∧
      (∀ i,u i baseR=f i) ∧ finrank ℝ Outside=40 ∧
      c (outsideOf (targetOf baseR))=targetOf baseR ∧
      (∀ᶠ z in 𝓝 (outsideOf (targetOf baseR)), AnalyticAt ℝ c z ∧ outsideOf (c z)=z) ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),
        ((actualSpaces g y).card=1 ↔ c (outsideOf y)=y) ∧
        ((actualSpaces g y).card=1 ∨ (actualSpaces g y).card=16 ∨ (actualSpaces g y).card=17 ∨
           (actualSpaces g y).card=19 ∨ (actualSpaces g y).card=21) ∧
        ∀ p, AnalyticAt ℝ (g p) y ∧ targetOf (g p y)=y ∧
          (∀ i∈p.val,some (u i (g p y))∈(rawData (g p y)).positions) ∧
          ∃ S, StructureCompetition.PencilSelection.Program StructureCompetition.PencilSelection.initial 7 S ∧ (rawData (g p y)).Y∈S := by
  obtain ⟨f,hfm,hfr,hfb⟩ := exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (hfr i)
  obtain ⟨g,c,H,hc,hg,hH,hpat,hcan,hy⟩ := ambient_graph_given f u hfm hfb hfr ha hb
  have hs := triple_forces_graph H c hH hpat hc hcan
    (hy.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)
  have hsep (i j : Fin 7) : ∀ᶠ x in 𝓝 baseR, i≠j → u i x≠u j x := by
    by_cases he : i=j
    · simp [he]
    · have hn : u i baseR-u j baseR≠0 := by
        rw [(hb i).start,(hb j).start]
        exact sub_ne_zero.mpr (fun eq=>he (hfm.injective eq))
      have ev := ((hb i).cont.sub (hb j).cont).eventually (isOpen_ne.mem_nhds hn)
      filter_upwards [ev] with x hx _
      exact sub_ne_zero.mp hx
  have hgt (p : PairIndex) : Tendsto (g p) (𝓝 (targetOf baseR)) (𝓝 baseR) := by
    have h := (hy.self_of_nhds.2.2.2.2.1 p).1.continuousAt.tendsto
    rw [hg p] at h
    exact h
  have hm := eventually_all.mpr fun p : PairIndex => (hgt p).eventually (complete_mark_list f hfm hfr u hb)
  have hsepAll := eventually_all.mpr fun p : PairIndex => (hgt p).eventually (eventually_all.mpr fun i => eventually_all.mpr (hsep i))
  refine ⟨f,u,g,c,hfm,hfr,ha,(fun i=>(hb i).start),outside_dim,hc,hcan,?_⟩
  filter_upwards [hy,hs,hm,hsepAll] with y hy hs hm hsep'
  have hone := hy.2.2.2.1
  refine ⟨hone,?_,?_⟩
  swap
  · intro p
    have hg' := hy.2.2.2.2.1 p
    have marks (i : Fin 7) (hi : i∈p.val) : some (u i (g p y))∈(rawData (g p y)).positions :=
      (hm p _).mpr ⟨i,rfl,hg'.2.2 i hi⟩
    refine ⟨hg'.1,hg'.2.1,marks,?_⟩
    obtain ⟨a,b,hn,eq⟩ := card_eq_two.mp (mem_powersetCard.mp p.property).2
    exact (rawData (g p y)).genuine (marks a (by simp [eq])) (marks b (by simp [eq]))
      (fun h => hsep' p a b hn (Option.some.inj h))

  by_cases h1 : c (outsideOf y)=y
  · exact Or.inl (hone.mpr h1)
  have hnocross : ∀ a b d:Fin 35,a<b→b<d→eligible a b d→¬(H a y=0 ∧ H b y=0 ∧ H d y=0) := by
    intro a b d ab bd he hz
    exact h1 ((hs a b d ab bd he).mp hz).symm
  have hwc : ∀ a b d,activeTriple (pairAssignment g y) a → activeTriple (pairAssignment g y) b →
      activeTriple (pairAssignment g y) d → a≠b → a≠d → b≠d → (a∪b∪d).card≤4 := by
    intro a b d ha hb hd hab had hbd
    obtain ⟨i,ei⟩ := tripleLabel_cover a ha.1
    obtain ⟨j,ej⟩ := tripleLabel_cover b hb.1
    obtain ⟨k,ek⟩ := tripleLabel_cover d hd.1
    have zi := (hy.1 i).mpr (ei ▸ ha)
    have zj := (hy.1 j).mpr (ej ▸ hb)
    have zk := (hy.1 k).mpr (ek ▸ hd)
    rw [←ei,←ej,←ek]
    exact no_cross_wall_any (fun t => H t y) hnocross i j k
      (fun eq=>hab (ei.symm.trans (eq ▸ ej))) (fun eq=>had (ei.symm.trans (eq ▸ ek)))
      (fun eq=>hbd (ej.symm.trans (eq ▸ ek))) zi zj zk
  rw [actualSpaces_card g y hy.2.2.2.2.2.2.2]
  exact noncentral_space_count _ hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hwc

#print axioms ambient_actual_counts
#print axioms triple_forces_graph
#print axioms no_cross_wall_any
end
end Chapter10.WeakJacobian.Paper.Pert
