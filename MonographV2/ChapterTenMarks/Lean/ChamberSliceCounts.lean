import ChamberLabelBridge
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Chamber Perturbed.Five Filter Topology Finset
open ChamberCombinatorics StructureCompetition.PencilSelection StructureCompetition.SevenMarks
noncomputable section
open Classical

def actualSpaces (g : PairIndex → Target → Raw45) (y : Target) : Finset Reg :=
  (spaces (pairAssignment g y)).image (fun x => (rawData x).P.U)

theorem actualSpaces_card (g : PairIndex → Target → Raw45) (y : Target)
    (h : ∀ p q : PairIndex, (rawData (g p y)).P.U=(rawData (g q y)).P.U ↔ g p y=g q y) :
    (actualSpaces g y).card=(spaces (pairAssignment g y)).card := by
  apply card_image_iff.mpr
  intro x hx z hz he
  obtain ⟨p,hp,hxp⟩ := mem_image.mp hx
  obtain ⟨q,hq,hzq⟩ := mem_image.mp hz
  rw [←hxp,←hzq] at he ⊢
  change (rawData (pairAssignment g y p)).P.U=(rawData (pairAssignment g y q)).P.U at he
  have eqP := assignment_on g y ⟨p,hp⟩
  have eqQ := assignment_on g y ⟨q,hq⟩
  change pairAssignment g y p=g ⟨p,hp⟩ y at eqP
  change pairAssignment g y q=g ⟨q,hq⟩ y at eqQ
  rw [eqP,eqQ] at he ⊢
  exact (h ⟨p,hp⟩ ⟨q,hq⟩).mp he

set_option maxHeartbeats 2000000 in
theorem actual_slice_counts :
    ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45),
      StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧
      (∀ᶠ y in 𝓝 (targetOf baseR), ∀ p : PairIndex,
        AnalyticAt ℝ (g p) y ∧ targetOf (g p y)=y ∧
        (∀ i∈p.val, some (u i (g p y))∈(rawData (g p y)).positions) ∧
        ∃ S, Program initial 7 S ∧ (rawData (g p y)).Y ∈ S) ∧
      (actualSpaces g (slice 0)).card=1 ∧
      ∀ᶠ x in 𝓝 (0:Slice3),
        (actualSpaces g (slice x)).card=1 ∨ (actualSpaces g (slice x)).card=16 ∨
        (actualSpaces g (slice x)).card=17 ∨ (actualSpaces g (slice x)).card=19 ∨
        (actualSpaces g (slice x)).card=21 := by
  obtain ⟨f,hfm,hfr,hfb⟩ := exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (hfr i)
  obtain ⟨g,U,hU,hg,hpair⟩ := actual_pair_fibers_given f u hfm hfr hfb hb ha
  obtain ⟨W,H,hH,hW,hpat⟩ := germ_rank_35_given f u hfm hfr hfb ha (fun i => (hb i).start)
  let h : Fin 35 → Slice3 → ℝ := fun i x => H i (slice x)
  have hA (i : Fin 35) : AnalyticAt ℝ (h i) 0 := by
    have hi := (hH i).2.2.2
    rw [←slice_start] at hi
    exact hi.fun_comp (f:=slice) slice_analytic
  have hZ (i : Fin 35) : h i 0=0 := by simp only [h,slice_start]; exact (hH i).2.2.1
  have hRank : rankPattern (fun i => gradient (h i)) := by
    have he : (fun i => gradient (h i)) = fun i => targetWallGrad (H i) := by
      funext i
      exact slice_wall_gradient (H i) (hH i).2.2.2
    rw [he]; exact hpat
  have hIso := isolated_6405 h hA hZ hRank
  have hcont := slice_analytic.continuousAt.tendsto
  rw [slice_start] at hcont
  have hall := hcont.eventually hpair
  have hwalls := hcont.eventually (eventually_all.mpr hW)
  have hgt (p : PairIndex) : Tendsto (g p) (𝓝 (targetOf baseR)) (𝓝 baseR) := by
    have hc := (hpair.self_of_nhds.1 p).1.continuousAt.tendsto
    rw [hg p] at hc
    exact hc
  have hnear : ∀ᶠ y in 𝓝 (targetOf baseR), ∀ p : PairIndex,∀ t:Fin 35,g p y∈W t :=
    eventually_all.mpr fun p => eventually_all.mpr fun t =>
      (hgt p).eventually ((hH t).1.mem_nhds (hH t).2.1)
  have hmark := complete_mark_list f hfm hfr u hb
  have hgmark : ∀ᶠ y in 𝓝 (targetOf baseR), ∀ p : PairIndex,
      ∀ t : Option ℝ, t∈(rawData (g p y)).positions ↔ ∃ i,t=some (u i (g p y)) ∧ movingNormal (u i) (g p y)=0 :=
    eventually_all.mpr fun p => (hgt p).eventually hmark
  have hsep (i j:Fin 7) : ∀ᶠ x in 𝓝 baseR, i≠j → u i x ≠ u j x := by
    by_cases he : i=j
    · simp [he]
    · have hn : u i baseR - u j baseR ≠0 := by
        rw [(hb i).start,(hb j).start]
        exact sub_ne_zero.mpr (fun eq => he (hfm.injective eq))
      have ev := ((hb i).cont.sub (hb j).cont).eventually (isOpen_ne.mem_nhds hn)
      filter_upwards [ev] with x hx _
      exact sub_ne_zero.mp hx
  have hsepAll : ∀ᶠ y in 𝓝 (targetOf baseR), ∀ p : PairIndex, ∀ i j : Fin 7, i≠j → u i (g p y)≠u j (g p y) :=
    eventually_all.mpr fun p => (hgt p).eventually (eventually_all.mpr fun i => eventually_all.mpr (hsep i))
  refine ⟨f,u,g,hfm,hfr,?_,?_,?_⟩
  · filter_upwards [hpair,hgmark,hsepAll] with y hy hm hs
    intro p
    have mark (i : Fin 7) (hi : i∈p.val) : some (u i (g p y)) ∈ (rawData (g p y)).positions :=
      (hm p _).mpr ⟨i,rfl,(hy.1 p).2.2.2 i hi⟩
    refine ⟨(hy.1 p).1,(hy.1 p).2.2.1,mark,?_⟩
    obtain ⟨a,b,hn,eq⟩ := card_eq_two.mp (mem_powersetCard.mp p.property).2
    exact (rawData (g p y)).genuine (mark a (by simp [eq])) (mark b (by simp [eq]))
      (fun h => hs p a b hn (Option.some.inj h))
  · have hcen : actualSpaces g (slice 0) = {(rawData baseR).P.U} := by
      rw [slice_start]
      ext x
      simp only [actualSpaces,spaces,mem_image,mem_singleton]
      constructor
      · rintro ⟨z,⟨p,hp,he⟩,hz⟩
        have hp' : pairAssignment g (targetOf baseR) p = baseR := by
          rw [show p=(⟨p,hp⟩:PairIndex).val from rfl,assignment_on,hg]
        rw [←he,hp'] at hz
        exact hz.symm
      · rintro rfl
        let p : Finset (Fin 7) := {0,1}
        have hp : p∈pairLabels := by decide +kernel
        refine ⟨baseR,⟨p,hp,?_⟩,rfl⟩
        rw [show p=(⟨p,hp⟩:PairIndex).val from rfl,assignment_on,hg]
    rw [hcen,card_singleton]
  · filter_upwards [hall,hwalls,hcont.eventually hnear,hIso] with x hx hwall hgw hi
    by_cases h0 : x=0
    · subst x
      -- Directly all pair sections share the same center; no counting assumptions.
      have hs : spaces (pairAssignment g (slice 0)) = {baseR} := by
        rw [slice_start]
        ext z
        simp only [spaces,mem_image,mem_singleton]
        constructor
        · rintro ⟨p,hp,hz⟩
          have hp' : pairAssignment g (targetOf baseR) p=baseR := by
            rw [show p=(⟨p,hp⟩:PairIndex).val from rfl,assignment_on,hg]
          exact hz.symm.trans hp'
        · rintro rfl
          let p : Finset (Fin 7) := {0,1}
          have hp : p∈pairLabels := by decide +kernel
          refine ⟨p,hp,?_⟩
          rw [show p=(⟨p,hp⟩:PairIndex).val from rfl,assignment_on,hg]
      rw [actualSpaces,hs,image_singleton,card_singleton]
      exact Or.inl rfl
    · let y := slice x
      have hg' (p : PairIndex) := (hx.1 p).2
      have hcl := actual_clique u g U y hg' hx.2.1
      have hsz := actual_fiber_sizes u g U y hg' hx.2.1 hx.2.2.2
      have hWallZero (a : Finset (Fin 7)) (ac : activeTriple (pairAssignment g y) a) :
          ∃ t : Fin 35,labels3 t=a ∧ h t x=0 := by
        obtain ⟨t,ht⟩ := tripleLabel_cover a ac.1
        obtain ⟨w,hw,hs⟩ := ac.2
        obtain ⟨p,hp,hwp⟩ := mem_image.mp hw
        have hp' : g ⟨p,hp⟩ y=w := by
          rw [←assignment_on g y ⟨p,hp⟩]; exact hwp
        have hwW := hgw ⟨p,hp⟩ t
        rw [hp'] at hwW
        obtain ⟨_,hyt,hh⟩ := assigned_labels u g U y hg' hx.2.1 w hw
        have hJ : y∈jointImage u (labels3 t) (W t) := by
          refine ⟨w,hwW,hyt,?_⟩
          intro i hi
          have hh' := hs (ht ▸ hi)
          rw [hh] at hh'
          exact (mem_filter.mp hh').2
        exact ⟨t,ht,(hwall t).mp hJ⟩
      have hwc : ∀ a b c,activeTriple (pairAssignment g y) a → activeTriple (pairAssignment g y) b →
          activeTriple (pairAssignment g y) c → a≠b → a≠c → b≠c → (a∪b∪c).card≤4 := by
        intro a b c ha hb hc hab hac hbc
        obtain ⟨i,ri,zi⟩ := hWallZero a ha
        obtain ⟨j,rj,zj⟩ := hWallZero b hb
        obtain ⟨k,rk,zk⟩ := hWallZero c hc
        rw [←ri,←rj,←rk]
        exact wall_unordered h x hi h0 i j k
          (fun eq => hab (ri.symm.trans (eq ▸ rj)))
          (fun eq => hac (ri.symm.trans (eq ▸ rk)))
          (fun eq => hbc (rj.symm.trans (eq ▸ rk))) zi zj zk
      rw [actualSpaces_card g y hx.2.2.1]
      exact noncentral_space_count _ hcl hsz hwc

#print axioms actual_slice_counts
end
end Chapter10.WeakJacobian.Paper.Pert
