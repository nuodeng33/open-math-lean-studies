import ChamberAmbientRank
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Module
open Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false

abbrev OutsideIndex := {k : Fin 43 // k.val ≠ 3 ∧ k.val ≠ 5 ∧ k.val ≠ 6}
abbrev Outside := OutsideIndex → ℝ
def outsideOf (y : Target) : Outside := fun k => y k.val
def keep43 (k : Fin 45) : Prop := k.val<43 ∧ k.val≠3 ∧ k.val≠5 ∧ k.val≠6
instance (k : Fin 45) : Decidable (keep43 k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
def insertOutside (t : Outside) : Raw45 :=
  fun k => if h : keep43 k then t ⟨⟨k.val,h.1⟩,h.2⟩ else 0

theorem outside_dim : finrank ℝ Outside = 40 := by
  rw [Module.finrank_fintype_fun_eq_card]
  decide +kernel

theorem keep_iff (k : Fin 45) : keep43 k ↔ dirInv k = none := by
  revert k; decide +kernel
theorem outside_analytic (y : Target) : AnalyticAt ℝ outsideOf y := by
  apply analyticAt_pi_iff.mpr
  intro k
  apply ContDiffAt.analyticAt
  unfold outsideOf
  fun_prop

theorem insertOutside_analytic (t : Outside) : AnalyticAt ℝ insertOutside t := by
  apply analyticAt_pi_iff.mpr
  intro k
  by_cases h : keep43 k
  · simp only [insertOutside,h,dite_true]
    apply ContDiffAt.analyticAt
    fun_prop
  · simp [insertOutside,h,analyticAt_const]

theorem joint_center (u : Fin 7 → Raw45 → ℝ) :
    jointAll u baseR = insertOutside (outsideOf (targetOf baseR)) := by
  funext k
  cases e : dirInv k with
  | none =>
    have h := (keep_iff k).mpr e
    simp [jointAll,e,insertOutside,h,outsideOf,targetOf,Data.ordinary,coords,h.1]
  | some j =>
    have h : ¬ keep43 k := by rw [keep_iff,e];simp
    simp [jointAll,e,insertOutside,h,movingNormal,pairNormal_flat]

theorem joint_eq_outside (u : Fin 7 → Raw45 → ℝ) (x : Raw45) (z : Outside) :
    jointAll u x=insertOutside z ↔ outsideOf (targetOf x)=z ∧
       ∀ j : Fin 5,movingNormal (u (fiveMark j)) x=0 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · funext k
      let j : Fin 45 := ⟨k.val.val,by have := k.val.isLt;omega⟩
      have hj : keep43 j := ⟨k.val.isLt,k.property⟩
      have hz := congrFun h j
      have hn := (keep_iff j).mp hj
      simpa [jointAll,coords,hn,hj,j,insertOutside,outsideOf,targetOf,Data.ordinary] using hz
    · intro j
      have hz := congrFun h (dirIndex j)
      have hn : ¬ keep43 (dirIndex j) := by rw [keep_iff,dirInv_left];simp
      simpa [jointAll,dirInv_left,insertOutside,hn] using hz
  · rintro ⟨h,hn⟩
    funext k
    cases e : dirInv k with
    | none =>
      have hj := (keep_iff k).mpr e
      simpa [jointAll,coords,e,insertOutside,hj,hj.1,outsideOf,targetOf,Data.ordinary] using congrFun h ⟨⟨k.val,hj.1⟩,hj.2⟩
    | some j =>
      have hj : ¬ keep43 k := by rw [keep_iff,e];simp
      simp [jointAll,e,insertOutside,hj,hn j]

set_option maxHeartbeats 2000000 in
theorem one_space_weak_chart (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ)
    (hfm : StrictMono f) (hfb : ∀ i,(rootBox i).holds (f i)) (hr : ∀ i,Example.R true (f i)=0)
    (ha : ∀ i,AnalyticAt ℝ (u i) baseR)
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) :
    ∃ (U : Set Raw45) (c : Outside→Raw45), U∈𝓝 baseR ∧ c (outsideOf (targetOf baseR))=baseR ∧
      (∀ᶠ t in 𝓝 (outsideOf (targetOf baseR)), AnalyticAt ℝ c t ∧ c t∈U ∧
        outsideOf (targetOf (c t))=t ∧ ∀ i,movingNormal (u i) (c t)=0) ∧
      (∀ x∈U,∀ y∈U, outsideOf (targetOf x)=outsideOf (targetOf y) →
        (∀ i,movingNormal (u i) x=0) → (∀ i,movingNormal (u i) y=0) → x=y) := by
  let G := jointAll u
  have ga : AnalyticAt ℝ G baseR := joint_analytic f u hr ha (fun i => (hb i).start)
  have hi : Function.Injective (fderiv ℝ G baseR).toLinearMap :=
    joint_deriv_inj f u hfb hr ha (fun i => (hb i).start)
  let L := fderiv ℝ G baseR
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : finrank ℝ Raw45=finrank ℝ Raw45)).mp hi⟩
  let e := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have he : fderiv ℝ G baseR=(e : Raw45→L[ℝ]Raw45) := rfl
  have hs := ga.hasStrictFDerivAt
  rw [he] at hs
  let H := hs.toOpenPartialHomeomorph G
  have source : baseR∈H.source := hs.mem_toOpenPartialHomeomorph_source
  have target : G baseR∈H.target := H.map_source source
  have ga' : AnalyticAt ℝ H.symm (G baseR) := H.analyticAt_symm' source ga he
  have eq : G baseR=insertOutside (outsideOf (targetOf baseR)) := joint_center u
  let c (t : Outside) := H.symm (insertOutside t)
  have c0 : c (outsideOf (targetOf baseR))=baseR := by
    change H.symm (insertOutside _) = baseR
    rw [←eq];exact H.left_inv source
  obtain ⟨V,hV,_,hVfive,_⟩ := actual_chamber_model_given f u hfm hr hfb hb ha
  let U := H.source∩V
  have hU : U∈𝓝 baseR := inter_mem (H.open_source.mem_nhds source) hV
  have ht : ∀ᶠ z in 𝓝 (G baseR), z∈H.target := H.open_target.mem_nhds target
  have hga := ht.and ga'.eventually_analyticAt
  rw [eq] at hga
  have hnear := (insertOutside_analytic (outsideOf (targetOf baseR))).continuousAt.tendsto.eventually hga
  have hc : ContinuousAt c (outsideOf (targetOf baseR)) := by
    have p : AnalyticAt ℝ H.symm (insertOutside (outsideOf (targetOf baseR))) := by rw [←eq];exact ga'
    exact (p.fun_comp (f:=insertOutside) (insertOutside_analytic _)).continuousAt
  have ht : Tendsto c (𝓝 (outsideOf (targetOf baseR))) (𝓝 baseR) := by
    have h := hc.tendsto;rw [c0] at h;exact h
  refine ⟨U,c,hU,c0,?_,?_⟩
  · filter_upwards [hnear,ht.eventually hU] with t ht hu
    have e : jointAll u (c t)=insertOutside t := H.right_inv ht.1
    obtain ⟨he,hn⟩ := (joint_eq_outside u _ _).mp e
    exact ⟨ht.2.fun_comp (f:=insertOutside) (insertOutside_analytic _),hu,he,
      hVfive _ hu.2 fiveMark fiveMark_mono hn⟩
  · intro x hx y hy eq h1 h2
    apply H.injOn hx.1 hy.1
    have e1 := (joint_eq_outside u x (outsideOf (targetOf y))).mpr ⟨eq,fun j => h1 _⟩
    have e2 := (joint_eq_outside u y (outsideOf (targetOf y))).mpr ⟨rfl,fun j => h2 _⟩
    exact e1.trans e2.symm

#print axioms outside_dim
#print axioms one_space_weak_chart
end
end Chapter10.WeakJacobian.Paper.Pert
