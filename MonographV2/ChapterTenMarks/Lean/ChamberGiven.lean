import ChamberActualFibers
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology Set Module Perturbed.Five
open StructureCompetition.PencilSelection StructureCompetition.SevenMarks
noncomputable section
theorem actual_chamber_model_given (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (hfm : StrictMono f)
    (hfr : ∀ i, Example.R true (f i)=0) (hfb : ∀ i, (rootBox i).holds (f i))
    (hub : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i))
    (hua : ∀ i, AnalyticAt ℝ (u i) baseR) : ∃ (U : Set Raw45), U ∈ 𝓝 baseR ∧
    (∀ x ∈ U, ∀ t : Option ℝ, t ∈ (rawData x).positions ↔
      ∃ i, t=some (u i x) ∧ movingNormal (u i) x=0) ∧
    (∀ x ∈ U, ∀ v : Fin 5 → Fin 7, StrictMono v →
      (∀ i : Fin 5, movingNormal (u (v i)) x=0) → ∀ i : Fin 7, movingNormal (u i) x=0) ∧
    (∀ x ∈ U, ∀ y ∈ U, (rawData x).ordinary=(rawData y).ordinary →
      ((rawData x).P.U=(rawData y).P.U ↔ x=y)) := by
  obtain ⟨V,hV,hVinj⟩ := local_space_injective
  have hl := complete_mark_list f hfm hfr u hub
  have hfive (v : Fin 5 → Fin 7) :
      ∀ᶠ x in 𝓝 baseR, StrictMono v → (∀ i : Fin 5, movingNormal (u (v i)) x=0) →
        ∀ i : Fin 7, movingNormal (u i) x=0 := by
    by_cases hv : StrictMono v
    · filter_upwards [five_zeros_eventually f hfb hfr u hua (fun i => (hub i).start) v hv] with x hx _
      exact hx
    · simp [hv]
  let U : Set Raw45 := {x | x ∈ V ∧
    (∀ t : Option ℝ, t ∈ (rawData x).positions ↔ ∃ i, t=some (u i x) ∧ movingNormal (u i) x=0) ∧
    (∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i : Fin 5, movingNormal (u (v i)) x=0) →
        ∀ i : Fin 7, movingNormal (u i) x=0)}
  have hU : U ∈ 𝓝 baseR := (show ∀ᶠ x in 𝓝 baseR, x ∈ V from hV).and
    (hl.and (eventually_all.mpr hfive))
  refine ⟨U,hU,?_,?_,?_⟩
  · intro x hx
    exact hx.2.1
  · intro x hx
    exact hx.2.2
  · intro x hx y hy
    exact hVinj x hx.1 y hy.1


set_option maxHeartbeats 2000000 in
theorem actual_pair_fibers_given (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (hfm : StrictMono f)
    (hfr : ∀ i, Example.R true (f i)=0) (hfb : ∀ i, (rootBox i).holds (f i))
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i))
    (ha : ∀ i, AnalyticAt ℝ (u i) baseR) :
    ∃ (g : PairIndex → Target → Raw45) (U : Set Raw45),
    U∈𝓝 baseR ∧ (∀ p, g p (targetOf baseR)=baseR) ∧
    ∀ᶠ y in 𝓝 (targetOf baseR), (∀ p, AnalyticAt ℝ (g p) y ∧ g p y∈U ∧ targetOf (g p y)=y ∧
      ∀ i∈p.val,movingNormal (u i) (g p y)=0) ∧
      (∀ p,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y) ∧
      (∀ p q, (rawData (g p y)).P.U=(rawData (g q y)).P.U ↔ g p y=g q y) ∧
      (∀ x∈U,∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i,movingNormal (u (v i)) x=0) →
        ∀ i,movingNormal (u i) x=0) := by
  obtain ⟨V,hV,hl,hfive,hspace⟩ := actual_chamber_model_given f u hfm hfr hfb hb ha
  choose W g hW hg hnear hj using fun p : PairIndex =>
    weak_pair_index f u hfm hfr ha (fun i => (hb i).start) p
  let U : Set Raw45 := {x | x∈V ∧ ∀ p : PairIndex,x∈W p}
  have hU : U∈𝓝 baseR := (show ∀ᶠ x in 𝓝 baseR, x∈V from hV).and (eventually_all.mpr hW)
  have ht (p : PairIndex) : Tendsto (g p) (𝓝 (targetOf baseR)) (𝓝 baseR) := by
    have hc := (hnear p).self_of_nhds.1.continuousAt.tendsto
    rw [hg p] at hc
    exact hc
  have hw : ∀ᶠ y in 𝓝 (targetOf baseR), ∀ p : PairIndex, g p y ∈ U :=
    eventually_all.mpr fun p => (ht p).eventually hU
  have hh := eventually_all.mpr hnear
  refine ⟨g,U,hU,hg,?_⟩
  filter_upwards [hh,hw] with y hy hgy
  refine ⟨fun p => ⟨(hy p).1,hgy p,(hy p).2.2.1,(hy p).2.2.2⟩,?_,?_,?_⟩
  · intro p x hx he hzero
    exact hj p x (hx.2 p) (g p y) ((hgy p).2 p) (he.trans (hy p).2.2.1.symm) hzero (hy p).2.2.2
  · intro p q
    exact hspace _ (hgy p).1 _ (hgy q).1 ((hy p).2.2.1.trans (hy q).2.2.1.symm)
  · intro x hx
    exact hfive x hx.1


#print axioms actual_pair_fibers_given
#print axioms actual_chamber_model_given
end
end Chapter10.WeakJacobian.Paper.Pert
