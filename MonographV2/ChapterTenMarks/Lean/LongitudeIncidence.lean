import ChamberSliceCounts
import LongitudeAxis
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Finset
open Perturbed.Chamber Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
open Classical
set_option maxHeartbeats 2000000 in
theorem real_wall_incidence_axis (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (hfm : StrictMono f)
    (hfr : ∀ i, Example.R true (f i)=0) (hfb : ∀ i, (rootBox i).holds (f i))
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i))
    (ha : ∀ i, AnalyticAt ℝ (u i) baseR) :
    ∃ (g : PairIndex → Target → Raw45) (H : Fin 35 → Target → ℝ) (U : Set Raw45),
      U∈𝓝 baseR ∧ (∀ p, g p (targetOf baseR)=baseR) ∧
      (∀ t, H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
      (∀ t,targetWallGrad (H t) 0≠0) ∧ rankPattern (fun t => targetWallGrad (H t)) ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),
       (∀ p, AnalyticAt ℝ (g p) y ∧ g p y∈U ∧ targetOf (g p y)=y ∧
          ∀ i∈p.val,movingNormal (u i) (g p y)=0) ∧
       (∀ p,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y) ∧
       (∀ p q,(rawData (g p y)).P.U=(rawData (g q y)).P.U ↔ g p y=g q y) ∧
       (∀ x∈U,∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i,movingNormal (u (v i)) x=0) → ∀ i,movingNormal (u i) x=0) ∧
       (∀ t, H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) := by
  obtain ⟨g,U,hU,hg,hpair⟩ := actual_pair_fibers_given f u hfm hfr hfb hb ha
  obtain ⟨W,H,gW,hgW,hH,hW,haxis,hpat⟩ := germ_rank_35_witness_axis f u hfm hfr hfb ha (fun i => (hb i).start)
  have hgt (p : PairIndex) : Tendsto (g p) (𝓝 (targetOf baseR)) (𝓝 baseR) := by
    have hc := (hpair.self_of_nhds.1 p).1.continuousAt.tendsto
    rw [hg p] at hc
    exact hc
  have hwnear : ∀ᶠ y in 𝓝 (targetOf baseR),∀ t, gW t y∈U := by
    apply eventually_all.mpr
    intro t
    have ht := (hgW t).2.1.continuousAt.tendsto
    rw [(hgW t).1] at ht
    exact ht.eventually hU
  have hgne : ∀ᶠ y in 𝓝 (targetOf baseR),∀ p : PairIndex,∀ t:Fin 35,g p y∈W t :=
    eventually_all.mpr fun p => eventually_all.mpr fun t =>
      (hgt p).eventually ((hH t).1.mem_nhds (hH t).2.1)
  refine ⟨g,H,U,hU,hg,fun t => (hH t).2.2,haxis,hpat,?_⟩
  filter_upwards [hpair,hwnear,hgne,eventually_all.mpr hW,eventually_all.mpr (fun t => (hgW t).2.2.2)] with y hy hw hgn he hgw
  refine ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,?_⟩
  intro t
  have hcard : (labels3 t).card=3 := by
    obtain ⟨a,b⟩ := sorted_labels t
    exact card_eq_three.mpr ⟨_,_,_,a.ne,(a.trans b).ne,b.ne,rfl⟩
  have hg' (p : PairIndex) := (hy.1 p).2
  constructor
  · intro hz
    have h3 : movingNormal (u (label t 2)) (gW t y)=0 := by
      rw [(hgW t).2.2.1] at hz
      exact hz
    let p : PairIndex := ⟨{label t 0,label t 1},
      mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨_,_,(sorted_labels t).1.ne,rfl⟩⟩⟩
    have hz2 (i : Fin 7) (hi : i∈p.val) : movingNormal (u i) (gW t y)=0 := by
      simp only [p,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (hgw t).2.2.1
      · exact (hgw t).2.2.2
    have geq := hy.2.1 p (gW t y) (hw t) (hgw t).2.1 hz2
    have hmem : g p y∈spaces (pairAssignment g y) :=
      mem_image.mpr ⟨p.val,p.property,assignment_on g y p⟩
    obtain ⟨_,_,hlabels⟩ := assigned_labels u g U y hg' hy.2.1 (g p y) hmem
    refine ⟨hcard,g p y,hmem,?_⟩
    intro i hi
    rw [hlabels]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [←geq]
    simp only [labels3,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (hgw t).2.2.1
    · exact (hgw t).2.2.2
    · exact h3
  · rintro ⟨_,v,hv,hsub⟩
    obtain ⟨p,hp,hval⟩ := mem_image.mp hv
    have hp' : g ⟨p,hp⟩ y=v := by rw [←assignment_on g y ⟨p,hp⟩]; exact hval
    have hW' := hgn ⟨p,hp⟩ t
    rw [hp'] at hW'
    obtain ⟨_,hyt,hh⟩ := assigned_labels u g U y hg' hy.2.1 v hv
    apply (he t).mp
    refine ⟨v,hW',hyt,?_⟩
    intro i hi
    have hh' := hsub hi
    rw [hh] at hh'
    exact (mem_filter.mp hh').2

#print axioms real_wall_incidence_axis
end
end Chapter10.WeakJacobian.Paper.Pert
