import ChamberCombinatorics
import PairGerms
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Module
open StructureCompetition.PencilSelection StructureCompetition.SevenMarks
open ChamberCombinatorics
noncomputable section
set_option linter.unusedSimpArgs false

theorem weak_pair_unique (f:Fin 7 →ℝ) (u:Fin 7 →Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i, Example.R true (f i)=0) (ha:∀ i,AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i)
    (a b:Fin 7) (ne:a≠b) :
    ∃ (U:Set Raw45) (g:Target→Raw45), U∈𝓝 baseR ∧ g (targetOf baseR)=baseR ∧
      (∀ᶠ y in 𝓝 (targetOf baseR), AnalyticAt ℝ g y ∧ g y∈U ∧
         targetOf (g y)=y ∧ movingNormal (u a) (g y)=0 ∧ movingNormal (u b) (g y)=0) ∧
      (∀ x∈U, ∀ y∈U, targetOf x=targetOf y →
         movingNormal (u a) x=0 → movingNormal (u b) x=0 →
         movingNormal (u a) y=0 → movingNormal (u b) y=0 → x=y) := by
  let G:=stackMoving (u a) (u b)
  have ga:AnalyticAt ℝ G baseR:=stackMoving_analytic _ _ (fr _) (fr _) _ _ (ha _) (ha _) (h0 _) (h0 _)
  have hi : Function.Injective (fderiv ℝ G baseR).toLinearMap :=
    stackMoving_injective _ _ (fr _) (fr _) (fm.injective.ne ne) _ _ (ha _) (ha _) (h0 _) (h0 _)
  let L:=fderiv ℝ G baseR
  have hbij:Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : finrank ℝ Raw45=finrank ℝ Raw45)).mp hi⟩
  let e := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have he:fderiv ℝ G baseR=(e : Raw45→L[ℝ]Raw45):=rfl
  have hs:=ga.hasStrictFDerivAt
  rw [he] at hs
  let H:=hs.toOpenPartialHomeomorph G
  have source : baseR∈H.source := hs.mem_toOpenPartialHomeomorph_source
  have target : G baseR∈H.target := H.map_source source
  have ga' : AnalyticAt ℝ H.symm (G baseR) := H.analyticAt_symm' source ga he
  have eq : G baseR=insertTarget (targetOf baseR) := stack_center _ _
  let g (y:Target) := H.symm (insertTarget y)
  refine ⟨H.source,g,H.open_source.mem_nhds source,?_,?_,?_⟩
  · change H.symm (insertTarget _) = baseR
    rw [← eq];exact H.left_inv source
  · have ht : ∀ᶠ z in 𝓝 (G baseR), z∈H.target := H.open_target.mem_nhds target
    have hh := ht.and ga'.eventually_analyticAt
    rw [eq] at hh
    filter_upwards [(insert_analytic (targetOf baseR)).continuousAt.tendsto.eventually hh] with y hy
    have yg:g y∈H.source := H.map_target hy.1
    have ry : stackMoving (u a) (u b) (g y)=insertTarget y := H.right_inv hy.1
    exact ⟨hy.2.fun_comp (f:=insertTarget) (insert_analytic y),yg,(stack_eq_insert _ _ _ _).mp ry⟩
  · intro x hx y hy ht hax hbx hay hby
    apply H.injOn hx hy
    have hx' := (stack_eq_insert (u a) (u b) x (targetOf y)).mpr ⟨ht,hax,hbx⟩
    have hy' := (stack_eq_insert (u a) (u b) y (targetOf y)).mpr ⟨rfl,hay,hby⟩
    exact hx'.trans hy'.symm

abbrev PairIndex := {p : Finset (Fin 7) // p ∈ pairLabels}

theorem weak_pair_index (f:Fin 7 →ℝ) (u:Fin 7 →Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i, Example.R true (f i)=0) (ha:∀ i,AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i)
    (p : PairIndex) :
    ∃ (U:Set Raw45) (g:Target→Raw45), U∈𝓝 baseR ∧ g (targetOf baseR)=baseR ∧
      (∀ᶠ y in 𝓝 (targetOf baseR), AnalyticAt ℝ g y ∧ g y∈U ∧ targetOf (g y)=y ∧
        ∀ i∈p.val, movingNormal (u i) (g y)=0) ∧
      (∀ x∈U, ∀ y∈U, targetOf x=targetOf y →
        (∀ i∈p.val,movingNormal (u i) x=0) →
        (∀ i∈p.val,movingNormal (u i) y=0) → x=y) := by
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp p.property).2
  obtain ⟨U,g,hU,hg,hnear,hinj⟩ := weak_pair_unique f u fm fr ha h0 a b ne
  refine ⟨U,g,hU,hg,?_,?_⟩
  · filter_upwards [hnear] with y hy
    simp only [eq,Finset.mem_insert,Finset.mem_singleton]
    refine ⟨hy.1,hy.2.1,hy.2.2.1,?_⟩
    rintro i (rfl|rfl)
    · exact hy.2.2.2.1
    · exact hy.2.2.2.2
  · intro x hx y hy he h1 h2
    exact hinj x hx y hy he (h1 a (by simp [eq])) (h1 b (by simp [eq]))
      (h2 a (by simp [eq])) (h2 b (by simp [eq]))

set_option maxHeartbeats 2000000 in
theorem actual_pair_fibers :
    ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45) (U : Set Raw45),
    StrictMono f ∧ (∀ i, Example.R true (f i)=0) ∧ (∀ i, AnalyticAt ℝ (u i) baseR) ∧
    (∀ i, u i baseR=f i) ∧
    U∈𝓝 baseR ∧ (∀ p, g p (targetOf baseR)=baseR) ∧
    ∀ᶠ y in 𝓝 (targetOf baseR), (∀ p, AnalyticAt ℝ (g p) y ∧ g p y∈U ∧ targetOf (g p y)=y ∧
      ∀ i∈p.val,movingNormal (u i) (g p y)=0) ∧
      (∀ p,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y) ∧
      (∀ p q, (rawData (g p y)).P.U=(rawData (g q y)).P.U ↔ g p y=g q y) ∧
      (∀ x∈U,∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i,movingNormal (u (v i)) x=0) →
        ∀ i,movingNormal (u i) x=0) := by
  obtain ⟨f,u,V,hfm,hfr,hb,ha,hV,hl,hfive,hspace⟩ := actual_chamber_model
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
  refine ⟨f,u,g,U,hfm,hfr,ha,(fun i => (hb i).start),hU,hg,?_⟩
  filter_upwards [hh,hw] with y hy hgy
  refine ⟨fun p => ⟨(hy p).1,hgy p,(hy p).2.2.1,(hy p).2.2.2⟩,?_,?_,?_⟩
  · intro p x hx he hzero
    exact hj p x (hx.2 p) (g p y) ((hgy p).2 p) (he.trans (hy p).2.2.1.symm) hzero (hy p).2.2.2
  · intro p q
    exact hspace _ (hgy p).1 _ (hgy q).1 ((hy p).2.2.1.trans (hy q).2.2.1.symm)
  · intro x hx
    exact hfive x hx.1

#print axioms actual_pair_fibers
end
end Chapter10.WeakJacobian.Paper.Pert
