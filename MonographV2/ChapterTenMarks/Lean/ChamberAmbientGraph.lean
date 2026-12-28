import ChamberAmbientSection
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Finset
open Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
open Classical

theorem targetOf_analytic (z : Raw45) : AnalyticAt ℝ targetOf z := by
  apply analyticAt_pi_iff.mpr
  intro k
  have h := (eYout k.val).analyticAt z
  convert h using 1
  funext x
  exact output_eq k.val x

theorem all_pair_values_equal (g : PairIndex → Target → Raw45) (y : Target)
    (h : (spaces (pairAssignment g y)).card=1) :
    ∀ p q : PairIndex, g p y=g q y := by
  obtain ⟨w,hw⟩ := card_eq_one.mp h
  intro p q
  have hm (r : PairIndex) : g r y ∈ spaces (pairAssignment g y) :=
    mem_image.mpr ⟨r.val,r.property,assignment_on g y r⟩
  have hp := hm p
  have hq := hm q
  rw [hw,mem_singleton] at hp hq
  exact hp.trans hq.symm

theorem pair_with_label (i : Fin 7) : ∃ p : PairIndex, i∈p.val := by
  let j : Fin 7 := if i=0 then 1 else 0
  have h : i≠j := by
    by_cases h' : i=0
    · simp [j,h']
    · simp [j,h']
  exact ⟨⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j,h,rfl⟩⟩⟩,by simp⟩

def p01 : PairIndex := ⟨{0,1},by decide +kernel⟩

theorem all_values_card_one (g : PairIndex → Target → Raw45) (y : Target) (w : Raw45)
    (h : ∀ p : PairIndex, g p y=w) : (spaces (pairAssignment g y)).card=1 := by
  apply card_eq_one.mpr
  refine ⟨w,?_⟩
  ext x
  simp only [spaces,mem_image,mem_singleton]
  constructor
  · rintro ⟨p,hp,he⟩
    rw [show p=(⟨p,hp⟩:PairIndex).val from rfl,assignment_on,h] at he
    exact he.symm
  · rintro rfl
    exact ⟨p01.val,p01.property,(assignment_on g y p01).trans (h p01)⟩

set_option maxHeartbeats 2000000 in
theorem ambient_graph_given (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ)
    (hfm : StrictMono f) (hfb : ∀ i,(rootBox i).holds (f i)) (hr : ∀ i,Example.R true (f i)=0)
    (ha : ∀ i,AnalyticAt ℝ (u i) baseR)
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) :
    ∃ (g : PairIndex → Target → Raw45) (c : Outside → Target) (H : Fin 35 → Target → ℝ),
      c (outsideOf (targetOf baseR))=targetOf baseR ∧ (∀ p,g p (targetOf baseR)=baseR) ∧
      (∀ t,H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
      rankPattern (fun t => targetWallGrad (H t)) ∧
      (∀ᶠ z in 𝓝 (outsideOf (targetOf baseR)), AnalyticAt ℝ c z ∧ outsideOf (c z)=z) ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),
        (∀ t,H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
        (∀ t,H t (c (outsideOf y))=0) ∧
        outsideOf (c (outsideOf y))=outsideOf y ∧
        ((actualSpaces g y).card=1 ↔ c (outsideOf y)=y) ∧
        (∀ p,AnalyticAt ℝ (g p) y ∧ targetOf (g p y)=y ∧
          ∀ i∈p.val,movingNormal (u i) (g p y)=0) ∧
        (∀ w∈spaces (pairAssignment g y), ∀ q∈pairLabels,q⊆labels (pairAssignment g y) w→pairAssignment g y q=w) ∧
        (∀ w∈spaces (pairAssignment g y),
           (labels (pairAssignment g y) w).card=2 ∨ (labels (pairAssignment g y) w).card=3 ∨
           (labels (pairAssignment g y) w).card=4 ∨ (labels (pairAssignment g y) w).card=7) ∧
        (∀ p q,(rawData (g p y)).P.U=(rawData (g q y)).P.U ↔ g p y=g q y) := by
  obtain ⟨g,H,U,hU,hg,hH,hpat,hy⟩ := real_wall_incidence f u hfm hr hfb hb ha
  obtain ⟨V,d,hV,hd,hn,uniq⟩ := one_space_weak_chart f u hfm hfb hr ha hb
  let c : Outside→Target := targetOf ∘ d
  have c0 : c (outsideOf (targetOf baseR))=targetOf baseR := by simp [c,hd]
  have hcan : ∀ᶠ z in 𝓝 (outsideOf (targetOf baseR)), AnalyticAt ℝ c z ∧ outsideOf (c z)=z := by
    filter_upwards [hn] with z hz
    exact ⟨(targetOf_analytic (d z)).comp hz.1,hz.2.2.1⟩
  have ht : Tendsto outsideOf (𝓝 (targetOf baseR)) (𝓝 (outsideOf (targetOf baseR))) := (outside_analytic _).continuousAt.tendsto
  have hgd (p : PairIndex) : Tendsto (g p) (𝓝 (targetOf baseR)) (𝓝 baseR) := by
    have hh := (hy.self_of_nhds.1 p).1.continuousAt.tendsto
    rw [hg p] at hh
    exact hh
  have hgw : ∀ᶠ y in 𝓝 (targetOf baseR), ∀ p, g p y∈V :=
    eventually_all.mpr fun p => (hgd p).eventually hV
  have hdnear : Tendsto d (𝓝 (outsideOf (targetOf baseR))) (𝓝 baseR) := by
    have hh := hn.self_of_nhds.1.continuousAt.tendsto
    rw [hd] at hh
    exact hh
  have hdu := ht.eventually (hdnear.eventually hU)
  have hcnear : Tendsto (fun y => c (outsideOf y)) (𝓝 (targetOf baseR)) (𝓝 (targetOf baseR)) := by
    have hh := hcan.self_of_nhds.1.continuousAt.tendsto
    rw [c0] at hh
    exact hh.comp ht
  refine ⟨g,c,H,c0,hg,hH,hpat,hcan,?_⟩
  filter_upwards [hy,hgw,ht.eventually hn,hdu,hcnear.eventually hy] with y e gw nd du ecanonical
  have hg' (p : PairIndex) := (e.1 p).2
  have hcl := actual_clique u g U y hg' e.2.1
  have hsz := actual_fiber_sizes u g U y hg' e.2.1 e.2.2.2.1
  have cd : c (outsideOf y)=targetOf (d (outsideOf y)) := rfl
  have hsame : (actualSpaces g y).card=1 ↔ c (outsideOf y)=y := by
    constructor
    · intro h
      rw [actualSpaces_card g y e.2.2.1] at h
      have heq := all_pair_values_equal g y h
      have h0 : ∀ i,movingNormal (u i) (g p01 y)=0 := by
        intro i
        obtain ⟨p,hmem⟩ := pair_with_label i
        rw [heq p01 p]
        exact (e.1 p).2.2.2 i hmem
      have hi : outsideOf (targetOf (g p01 y))=outsideOf (targetOf (d (outsideOf y))) := by
        rw [(e.1 p01).2.2.1,nd.2.2.1]
      have hweak := uniq _ (gw _) _ nd.2.1 hi h0 nd.2.2.2
      rw [cd,←hweak,(e.1 p01).2.2.1]
    · intro he
      rw [actualSpaces_card g y e.2.2.1]
      apply all_values_card_one g y (d (outsideOf y))
      intro p
      exact (e.2.1 p _ du he (fun i _ => nd.2.2.2 i)).symm
  have hcz : ∀ t,H t (c (outsideOf y))=0 := by
    intro t
    apply (ecanonical.2.2.2.2 t).mpr
    have hp : ∀ p : PairIndex,g p (c (outsideOf y))=d (outsideOf y) := by
      intro p
      exact (ecanonical.2.1 p _ du rfl (fun i _ => nd.2.2.2 i)).symm
    have hm : d (outsideOf y)∈spaces (pairAssignment g (c (outsideOf y))) :=
      mem_image.mpr ⟨p01.val,p01.property,(assignment_on g _ p01).trans (hp _)⟩
    have hgf (p : PairIndex) := (ecanonical.1 p).2
    obtain ⟨_,_,he⟩ := assigned_labels u g U (c (outsideOf y)) hgf ecanonical.2.1 _ hm
    exact ⟨labels3_card t,_,hm,fun i hi => he ▸ mem_filter.mpr ⟨mem_univ _,nd.2.2.2 i⟩⟩
  exact ⟨e.2.2.2.2,hcz,nd.2.2.1,hsame,fun p=>⟨(e.1 p).1,(e.1 p).2.2.1,(e.1 p).2.2.2⟩,hcl,hsz,e.2.2.1⟩

#print axioms ambient_graph_given
end
end Chapter10.WeakJacobian.Paper.Pert
