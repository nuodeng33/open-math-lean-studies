import PertPrograms
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Module
open StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false
def targetOf (x:Raw45) : Target := (rawData x).ordinary
def jointImage (u : Fin 7 → Raw45 → ℝ) (S : Finset (Fin 7)) (U : Set Raw45) : Set Target :=
  {y | ∃ x ∈ U, targetOf x=y ∧ ∀ i∈S, movingNormal (u i) x=0}
theorem stack_eq_insert (u v:Raw45→ℝ) (x:Raw45) (y:Target) :
    stackMoving u v x = insertTarget y ↔ targetOf x=y ∧ movingNormal u x=0 ∧ movingNormal v x=0 := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · funext k
      simpa [targetOf,stackMoving,insertTarget,Data.ordinary,k.isLt] using congrFun h ⟨k.val,by omega⟩
    · simpa [stackMoving,insertTarget] using congrFun h (43 : Fin 45)
    · simpa [stackMoving,insertTarget] using congrFun h (44 : Fin 45)
  · rintro ⟨h,hu,hv⟩
    funext k
    by_cases hk:k.val<43
    · simpa [targetOf,stackMoving,insertTarget,Data.ordinary,hk] using congrFun h ⟨k.val,hk⟩
    · by_cases z:k.val=43 <;> simp [stackMoving,insertTarget,hk,z,hu,hv]
theorem analytic_pair_germ (f:Fin 7 →ℝ) (u:Fin 7 →Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i, Example.R true (f i)=0) (ha:∀ i,AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i)
    (a b:Fin 7) (ne:a≠b) :
    ∃ (U:Set Raw45) (g:Target→Raw45), IsOpen U ∧ baseR∈U ∧ g (targetOf baseR)=baseR ∧
      ∀ᶠ y in 𝓝 (targetOf baseR), AnalyticAt ℝ g y ∧ stackMoving (u a) (u b) (g y)=insertTarget y ∧
      (∀ (S:Finset (Fin 7)), a∈S → b∈S →
        (y∈jointImage u S U ↔ ∀ i∈S, movingNormal (u i) (g y)=0)) := by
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
  refine ⟨H.source,g,H.open_source,source,?_,?_⟩
  · change H.symm (insertTarget _) = baseR
    rw [← eq];exact H.left_inv source
  · have ht : ∀ᶠ z in 𝓝 (G baseR), z∈H.target := H.open_target.mem_nhds target
    have hh := ht.and ga'.eventually_analyticAt
    rw [eq] at hh
    filter_upwards [(insert_analytic (targetOf baseR)).continuousAt.tendsto.eventually hh] with y hy
    have hy₁ : insertTarget y∈H.target := hy.1
    have yg:g y∈H.source := H.map_target hy₁
    have ry : stackMoving (u a) (u b) (g y)=insertTarget y := H.right_inv hy₁
    refine ⟨hy.2.fun_comp (f:=insertTarget) (insert_analytic y),ry,?_⟩
    intro S as bs
    constructor
    · rintro ⟨x,hx,yx,hxS⟩
      have sx:= (stack_eq_insert (u a) (u b) x y).mpr ⟨yx,hxS a as,hxS b bs⟩
      have xg : x=g y := H.injOn hx yg (sx.trans ry.symm)
      rwa [← xg]
    · intro h
      exact ⟨g y,yg,((stack_eq_insert (u a) (u b) _ _).mp ry).1,h⟩
end
end Chapter10.WeakJacobian.Paper.Pert
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
open StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 1000000 in
theorem common_pair_intersections (f:Fin 7 →ℝ) (u:Fin 7 →Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i, Example.R true (f i)=0) (ha:∀ i,AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i)
    (a b:Fin 7) (ne:a≠b) :
    ∃ U:Set Raw45, IsOpen U ∧ baseR∈U ∧
    ∀ᶠ y in 𝓝 (targetOf baseR), ∀ S T : Finset (Fin 7), a∈S → b∈S → a∈T → b∈T →
      ((y ∈ jointImage u S U ∧ y∈jointImage u T U) ↔ y∈jointImage u (S∪T) U) := by
  obtain ⟨U,g,hU,hc,_hg,he⟩ := analytic_pair_germ f u fm fr ha h0 a b ne
  refine ⟨U,hU,hc,?_⟩
  filter_upwards [he] with y hy
  intro S T as bs at' bt
  constructor
  · rintro ⟨xs,xt⟩
    apply (hy.2.2 (S∪T) (Finset.mem_union_left _ as) (Finset.mem_union_left _ bs)).2
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact (hy.2.2 S as bs).1 xs i h
    · exact (hy.2.2 T at' bt).1 xt i h
  · intro h
    have h':= (hy.2.2 (S∪T) (Finset.mem_union_left _ as) (Finset.mem_union_left _ bs)).1 h
    exact ⟨(hy.2.2 S as bs).2 (fun i hi => h' i (Finset.mem_union_left _ hi)),
      (hy.2.2 T at' bt).2 (fun i hi => h' i (Finset.mem_union_right _ hi))⟩
#print axioms common_pair_intersections
end
end Chapter10.WeakJacobian.Paper.Pert
