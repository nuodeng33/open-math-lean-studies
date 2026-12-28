import ChamberStrata
import StratumCover
import LongitudeNonpolar
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
open Classical
set_option maxHeartbeats 2000000 in
theorem actual_stratified_counts :
    ∃ (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (g:PairIndex→Target→Raw45) (H:Fin 35→Target→ℝ),
    StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧ (∀ i,AnalyticAt ℝ (u i) baseR) ∧
    (∀ i,u i baseR=f i) ∧ (actualSpaces g (slice 0)).card=1 ∧
    (∀ᶠ y in 𝓝 (targetOf baseR), (∀ p,AnalyticAt ℝ (g p) y ∧ targetOf (g p y)=y ∧
      (∀ i∈p.val,some (u i (g p y))∈(rawData (g p y)).positions) ∧
      ∃ S,StructureCompetition.PencilSelection.Program StructureCompetition.PencilSelection.initial 7 S ∧ (rawData (g p y)).Y∈S) ∧
      ∀ t,H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
    ∀ᶠ r in 𝓝 (0:ℝ),0<r →
    let W:Fin 35→Set Slice3:=fun t=>wallSet (H t ∘ slice) r
    (∀ x,radiusSq x=r^2 →
      let n:=(wallIndices W x).card
      let c:=(actualSpaces g (slice x)).card
      (n=0 ∨ n=1 ∨ n=2 ∨ n=4) ∧ (n=0→c=21) ∧ (n=1→c=19) ∧ (n=2→c=17) ∧ (n=4→c=16)) ∧
    (∃ x,radiusSq x=r^2 ∧ (actualSpaces g (slice x)).card=21) ∧
    (∃ x,radiusSq x=r^2 ∧ (actualSpaces g (slice x)).card=19) ∧
    (∃ x,radiusSq x=r^2 ∧ (actualSpaces g (slice x)).card=17) ∧
    (∃ x,radiusSq x=r^2 ∧ (actualSpaces g (slice x)).card=16) :=by
  obtain ⟨f,hfm,hfr,hfb⟩ := exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (hfr i)
  obtain ⟨g,H,U,hU,hg,hH,haxis,hpat,hy⟩ := real_wall_incidence_axis f u hfm hfr hfb hb ha
  let h : Fin 35 → Slice3 → ℝ := fun t => H t ∘ slice
  have AA(t:Fin 35):AnalyticAt ℝ (h t) 0 := by
    apply AnalyticAt.comp _ slice_analytic
    rw [slice_start];exact (hH t).2
  have ZZ(t:Fin 35): h t 0=0 := by change H t (slice 0)=0;rw [slice_start];exact (hH t).1
  have pp:rankPattern (fun t=>gradient (h t)):=by
    simpa only [h,fun t=>slice_wall_gradient (H t) (hH t).2] using hpat
  have pole : ∀ᶠ r in 𝓝 (0:ℝ),∀ t,0<r→∀ x∈wallSet (h t) r,0<(x 1)^2+(x 2)^2 := by
    refine Filter.eventually_all.mpr (fun t=>wall_nonpolar_near _ (AA t) (ZZ t) ?_)
    simpa only [h,slice_wall_gradient (H t) (hH t).2] using haxis t
  have ts:Tendsto slice (𝓝 0) (𝓝 (targetOf baseR)):=by rw [←slice_start];exact slice_analytic.continuousAt.tendsto
  have hall := ts.eventually hy
  have cen : (actualSpaces g (slice 0)).card=1:=by
    rw [slice_start]
    have eq : actualSpaces g (targetOf baseR)={(rawData baseR).P.U}:=by
      ext v
      simp only [actualSpaces,spaces,Finset.mem_image,Finset.mem_singleton]
      constructor
      · rintro ⟨w,⟨p,hp,hw⟩,hv⟩
        have ep := (assignment_on g (targetOf baseR) ⟨p,hp⟩).trans (hg _)
        rw [←hw,ep] at hv
        exact hv.symm
      · rintro rfl
        let p : Finset (Fin 7):={0,1}
        have hp : p∈pairLabels:=by decide +kernel
        exact ⟨baseR,⟨p,hp,(assignment_on g _ ⟨p,hp⟩).trans (hg _)⟩,rfl⟩
    simp [eq]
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
    have h := (hy.self_of_nhds.1 p).1.continuousAt.tendsto
    rw [hg p] at h
    exact h
  have hm := eventually_all.mpr fun p : PairIndex => (hgt p).eventually (complete_mark_list f hfm hfr u hb)
  have hsepAll := eventually_all.mpr fun p : PairIndex => (hgt p).eventually (eventually_all.mpr fun i => eventually_all.mpr (hsep i))
  refine ⟨f,u,g,H,hfm,hfr,ha,(fun i=>(hb i).start),cen,?_,?_⟩
  · filter_upwards [hy,hm,hsepAll] with y hh hm hsep'
    refine ⟨?_,hh.2.2.2.2⟩
    intro p
    have hg' := hh.1 p
    have marks (i:Fin 7) (hi:i∈p.val) : some (u i (g p y))∈(rawData (g p y)).positions :=
      (hm p _).mpr ⟨i,rfl,hg'.2.2.2 i hi⟩
    refine ⟨hg'.1,hg'.2.2.1,marks,?_⟩
    obtain ⟨a,b,hn,eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp p.property).2
    exact (rawData (g p y)).genuine (marks a (by simp [eq])) (marks b (by simp [eq]))
      (fun h => hsep' p a b hn (Option.some.inj h))
  filter_upwards [all_wall_circles h AA ZZ pp,links_595 h AA ZZ pp,
    sphere_in _ hall,sphere_in _ (isolated_6405 h AA ZZ pp),pole]
    with r circ pair incidence iso pol
  intro hr
  let W : Fin 35→Set Slice3 := fun t => wallSet (H t ∘ slice) r
  have hp : ∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q} := by
    intro a b ab
    obtain ⟨p,q,ne,ze⟩ := pair hr a b ab
    refine ⟨p,q,ne,Eq.trans ?_ ze⟩
    ext x
    change ((radiusSq x=r^2 ∧ h a x=0) ∧ radiusSq x=r^2 ∧ h b x=0) ↔ _
    simp only [mem_ofPred_eq]
    exact ⟨fun e=>⟨e.1.1,e.1.2,e.2.2⟩,fun e=>⟨⟨e.1,e.2.1⟩,e.1,e.2.2⟩⟩
  have nozero (x:Slice3)(rad:radiusSq x=r^2):x≠0:=by
    rintro rfl;simp [radiusSq] at rad;exact (sq_pos_of_pos hr).ne rad
  have hc : ∀ a b c:Fin 35,a<b→b<c→eligible a b c→W a∩W b∩W c=∅ := by
    intro a b c ab bc he
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    exact nozero x hx.1.1.1 ((iso x hx.1.1.1 a b c ab bc he).mp ⟨hx.1.1.2,hx.1.2.2,hx.2.2⟩)
  have hwalls (x:Slice3)(rad:radiusSq x=r^2) : ∀ a b c,activeTriple (pairAssignment g (slice x)) a →
      activeTriple (pairAssignment g (slice x)) b → activeTriple (pairAssignment g (slice x)) c →
      a≠b → a≠c → b≠c → (a∪b∪c).card≤4 := by
      have hh := (incidence x rad).2.2.2.2
      intro a b c ha hb hc hab hac hbc
      obtain ⟨i,ri⟩ := tripleLabel_cover a ha.1
      obtain ⟨j,rj⟩ := tripleLabel_cover b hb.1
      obtain ⟨k,rk⟩ := tripleLabel_cover c hc.1
      have zi : h i x = 0 := (hh i).mpr (ri ▸ ha)
      have zj : h j x = 0 := (hh j).mpr (rj ▸ hb)
      have zk : h k x = 0 := (hh k).mpr (rk ▸ hc)
      rw [←ri,←rj,←rk]
      exact wall_unordered h x (iso x rad) (nozero x rad) i j k
        (fun eq => hab (ri.symm.trans (eq ▸ rj)))
        (fun eq => hac (ri.symm.trans (eq ▸ rk)))
        (fun eq => hbc (rj.symm.trans (eq ▸ rk))) zi zj zk
  have special : ∀ a b:Fin 35,a<b→(labels3 a∪labels3 b).card<5→∀ x∈W a∩W b,(wallIndices W x).card=4 := by
    intro a b ab small x hx
    have rad : radiusSq x=r^2 := hx.1.1
    have hyx := incidence x rad
    have hh := hyx.2.2.2.2
    have hg' (p : PairIndex) := (hyx.1 p).2
    have hcl := actual_clique u g _ (slice x) hg' hyx.2.1
    have hw : wallIndices W x=activeWalls H (slice x) := by
      ext t
      simp only [mem_wallIndices,activeWalls,Finset.mem_filter,Finset.mem_univ,true_and]
      change (radiusSq x=r^2 ∧ H t (slice x)=0) ↔ H t (slice x)=0
      simp [rad]
    rw [hw]
    exact special_vertex4 (pairAssignment g (slice x)) H (slice x) hcl hh (hwalls x rad) a b ab.ne hx.1.2 hx.2.2 (by omega)
  obtain ⟨h2,h4,ht⟩ := geometry_vertex_count W hp hc special
  have prof(x:Slice3)(rad:radiusSq x=r^2):
      let n:=(wallIndices W x).card
      let c:=(actualSpaces g (slice x)).card
      (n=0→c=21) ∧ (n=1→c=19) ∧ (n=2→c=17) ∧ (n=4→c=16) :=by
    obtain hyx := incidence x rad
    have hh := hyx.2.2.2.2
    have hg' (p:PairIndex):= (hyx.1 p).2
    have hcl := actual_clique u g _ (slice x) hg' hyx.2.1
    have hsz := actual_fiber_sizes u g _ (slice x) hg' hyx.2.1 hyx.2.2.2.1
    have eq:(wallIndices W x).image labels3=actualTriples (pairAssignment g (slice x)):=by
      ext t
      rw [Finset.mem_image,mem_actualTriples]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (hh i).mp (mem_wallIndices.mp hi).2
      · intro ac
        obtain ⟨i,ei⟩:=tripleLabel_cover t ac.1
        exact ⟨i,mem_wallIndices.mpr ⟨rad,(hh i).mpr (ei ▸ ac)⟩,ei⟩
    have ecard:=congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ tripleLabel_inj] at ecard
    dsimp only
    rw [ecard,actualSpaces_card g _ hyx.2.2.1]
    exact wall_space_profile _ hcl hsz (hwalls x rad)
  obtain ⟨⟨x,zx,w0⟩,edge,⟨y,zy,w2⟩,⟨z,zz,w4⟩⟩:=sphere_stratum_witnesses W r hr
    (fun _ _ hx=>hx.1) circ (fun i=>pol i hr) h2 h4 ht
  obtain ⟨a,wa,w1⟩:=edge 0
  exact ⟨fun b hb=>⟨wall_classes_exhaust W h2 h4 ht b,prof b hb⟩,⟨x,zx,(prof x zx).1 w0⟩,⟨a,wa.1,(prof a wa.1).2.1 w1⟩,
      ⟨y,zy,(prof y zy).2.2.1 w2⟩,⟨z,zz,(prof z zz).2.2.2 w4⟩⟩
#print axioms actual_stratified_counts
end
end Chapter10.WeakJacobian.Paper.Pert
