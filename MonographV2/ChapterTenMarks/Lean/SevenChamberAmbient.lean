import ChamberAmbientCount

/-! Transport the forty-parameter graph through uniqueness of the given local sections. -/
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
open Classical

theorem ambient_for_sections (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ)
    (hfm : StrictMono f) (hfb : ∀ i,(rootBox i).holds (f i)) (hfr : ∀ i,Example.R true (f i)=0)
    (ha : ∀ i,AnalyticAt ℝ (u i) baseR)
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i))
    (g₀ : PairIndex → Target → Raw45) (U : Set Raw45) (hU : U ∈ 𝓝 baseR)
    (huq : ∀ᶠ y in 𝓝 (targetOf baseR), ∀ p : PairIndex, ∀ x∈U, targetOf x=y →
      (∀ i∈p.val,movingNormal (u i) x=0) → x=g₀ p y) :
    ∃ c : Outside → Target, c (outsideOf (targetOf baseR))=targetOf baseR ∧
      (∀ᶠ z in 𝓝 (outsideOf (targetOf baseR)), AnalyticAt ℝ c z ∧ outsideOf (c z)=z) ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),
        ((actualSpaces g₀ y).card=1 ↔ c (outsideOf y)=y) ∧
        ((actualSpaces g₀ y).card=1 ∨ (actualSpaces g₀ y).card=16 ∨ (actualSpaces g₀ y).card=17 ∨
           (actualSpaces g₀ y).card=19 ∨ (actualSpaces g₀ y).card=21) := by
  obtain ⟨g,c,H,hc,hg,hH,hpat,hcan,hy⟩ := ambient_graph_given f u hfm hfb hfr ha hb
  have hs := triple_forces_graph H c hH hpat hc hcan
    (hy.mono fun _ h=>⟨h.2.1,h.2.2.1⟩)
  have hgt (p : PairIndex) : Tendsto (g p) (𝓝 (targetOf baseR)) (𝓝 baseR) := by
    have h := (hy.self_of_nhds.2.2.2.2.1 p).1.continuousAt.tendsto
    rw [hg p] at h
    exact h
  have hnear := eventually_all.mpr fun p : PairIndex => (hgt p).eventually hU
  refine ⟨c,hc,hcan,?_⟩
  filter_upwards [hy,hs,hnear,huq] with y hy hs hn uniq
  have agree (p : PairIndex) : g p y=g₀ p y := by
    have h := hy.2.2.2.2.1 p
    exact uniq p _ (hn p) h.2.1 h.2.2
  have e : pairAssignment g₀ y = pairAssignment g y := by
    funext q
    by_cases h : q ∈ pairLabels
    · exact (assignment_on g₀ y ⟨q,h⟩).trans
        ((agree ⟨q,h⟩).symm.trans (assignment_on g y ⟨q,h⟩).symm)
    · simp [pairAssignment,h]
  have eq : actualSpaces g₀ y = actualSpaces g y := by
    unfold actualSpaces
    rw [e]
  rw [eq]
  have hone := hy.2.2.2.1
  refine ⟨hone,?_⟩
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


#print axioms ambient_for_sections
end
end Chapter10.WeakJacobian.Paper.Pert
