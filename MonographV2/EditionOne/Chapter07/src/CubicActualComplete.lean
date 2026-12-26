module
public import StructureCompetition.Perturbation
public import StructureCompetition.StableCore.CoreEquivalence
@[expose] public section
noncomputable section
open Set Filter Topology
namespace StructureCompetition

private theorem actual_component_three_bands (f:ℝ→ℝ) {r:ℝ} (_hr:0<r)
    (hR:robustLocus f=({-r,r}:Set ℝ)ᶜ) (c:ConnectedComponents (robustLocus f)) :
    componentSet f c⊆Iio (-r) ∨ componentSet f c⊆Ioo (-r) r ∨ componentSet f c⊆Ioi r := by
  let A:=componentSet f c
  have hA : A⊆({-r,r}:Set ℝ)ᶜ := hR ▸ componentSet_subset_robustLocus f c
  have hm : -r∉A := fun hm=>hA hm (by simp)
  have hp : r∉A := fun hp=>hA hp (by simp)
  have hOrd := (isConnected_componentSet f c).isPreconnected.ordConnected
  obtain ⟨x,hx⟩:=componentSet_nonempty f c
  by_cases hx1:x< -r
  · left
    intro y hy
    by_contra h
    exact hm (hOrd.out hx hy ⟨hx1.le,le_of_not_gt h⟩)
  · have hx1':-r<x := lt_of_le_of_ne (le_of_not_gt hx1) (by intro e; exact hm (e.symm ▸ hx))
    by_cases hx2:x<r
    · right; left
      intro y hy
      refine ⟨?_,?_⟩
      · by_contra h
        exact hm (hOrd.out hy hx ⟨le_of_not_gt h,hx1'.le⟩)
      · by_contra h
        exact hp (hOrd.out hx hy ⟨hx2.le,le_of_not_gt h⟩)
    · have hx2':r<x := lt_of_le_of_ne (le_of_not_gt hx2) (by intro e; exact hp (e.symm ▸ hx))
      right; right
      intro y hy
      by_contra h
      exact hp (hOrd.out hy hx ⟨le_of_not_gt h,hx2'.le⟩)

/-- All three bands are actual robust components; their closed output family
therefore gives exactly the same menu errors. The actual stable locus agrees
because it lies between robust and pointwise open loci. -/
theorem cubic_actual_stable_two {a:ℝ} (ha0:0<a) (ha1:a<1) :
    let f : ℝ→ℝ := fun t=>t^3-a*t
    let r:=Real.sqrt (a/3)
    let K:Set ℝ:={-1,1}
    stableCore f=robustLocus f ∧ W_M f K 1=W_R f K 1 ∧ W_M f K 1=1-2*r^3 ∧
      W_M f K 2=0 ∧ W_R f K 2=0 ∧ W_inf_M f K=0 ∧ W_inf_R f K=0 := by
  intro f r K
  let I : Fin 3→Set ℝ := ![Iio (-r),Ioo (-r) r,Ioi r]
  let S : Fin 3→Set ℝ := ![f '' Iio (-r),f '' Ioo (-r) r,f '' Ioi r]
  have hSI (i:Fin 3) : S i=f '' I i := by fin_cases i <;> rfl
  have hr : 0<r:=Real.sqrt_pos.mpr (by positivity)
  have hO : openLocus f=({-r,r}:Set ℝ)ᶜ := (cubic_perturbation_counterexample ha0 ha1).1
  have hR : robustLocus f=({-r,r}:Set ℝ)ᶜ := (cubic_perturbation_counterexample ha0 ha1).2.1
  have hM : stableCore f=robustLocus f := Subset.antisymm (hR.symm ▸ hO ▸ stableCore_subset_openLocus f) (robustLocus_subset_stableCore f)
  have hc (i:Fin 3) : IsConnected (I i) := by fin_cases i <;> simp [I,isConnected_Iio,isConnected_Ioi,isConnected_Ioo,show -r<r by linarith]
  have hsub (i:Fin 3) : I i⊆robustLocus f := by
    rw [hR]
    fin_cases i <;> intro t ht <;> simp [I] at ht <;> simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] <;> constructor <;> intro he <;> subst t <;> simp_all <;> linarith
  obtain ⟨c0,hc0⟩:=connected_subset_robustLocus_subset_component f (hc 0) (hsub 0)
  let _ : Nonempty (ConnectedComponents (robustLocus f)) := ⟨c0⟩
  let _ : Nonempty (ConnectedComponents (stableCore f)) := hM.symm ▸ inferInstance
  have hK : IsCompact K := (Set.finite_singleton (1:ℝ)).insert (-1) |>.isCompact
  have hne : K.Nonempty := ⟨1,by simp [K]⟩
  have hS (c:Fin 3) : (S c).Nonempty := by rw [hSI]; exact (hc c).nonempty.image f
  have hdom1 (c:ConnectedComponents (robustLocus f)) : ∃ i:Fin 3,closedAttainable (fun c=>f '' componentSet f c) c⊆closedAttainable S i := by
    rcases actual_component_three_bands f hr hR c with h|h|h
    · exact ⟨0,closure_mono (image_mono h)⟩
    · exact ⟨1,closure_mono (image_mono h)⟩
    · exact ⟨2,closure_mono (image_mono h)⟩
  have hdom2 (i:Fin 3) : ∃ c:ConnectedComponents (robustLocus f),closedAttainable S i⊆closedAttainable (fun c=>f '' componentSet f c) c := by
    obtain ⟨c,hc'⟩:=connected_subset_robustLocus_subset_component f (hc i) (hsub i)
    refine ⟨c,?_⟩
    unfold closedAttainable
    rw [hSI]
    exact closure_mono (image_mono hc')
  have hW := W_eq_of_mutual_domination (fun c=>f '' componentSet f c) S hK hne (fun c=>(componentSet_nonempty f c).image f) hS hdom1 hdom2
  have h1 : W S K 1=1-2*r^3 := by simpa [S,I,f,r,K] using (cubic_perturbation_counterexample ha0 ha1).2.2.2.2.2.2.1
  have hinf : W_inf S K=0 := by simpa [S,I,f,r,K] using (cubic_perturbation_counterexample ha0 ha1).2.2.2.2.2.1
  have hleft : closure (S 0)=Iic (2*r^3) := by simpa [S,I,f,r] using (cubic_perturbation_counterexample ha0 ha1).2.2.1
  have hright : closure (S 2)=Ici (-2*r^3) := by simpa [S,I,f,r] using (cubic_perturbation_counterexample ha0 ha1).2.2.2.2.1
  have h2 : W S K 2=0 := by
    apply le_antisymm
    · apply (W_le_iff_closed_nbhd_cover S hK hne (by decide) 0).mpr
      refine ⟨{0,2},by simp,by decide,?_⟩
      intro x hx
      have hx' : x= -1∨x=1 := by simpa [K] using hx
      rcases hx' with rfl|rfl
      · apply mem_iUnion₂.mpr; refine ⟨0,by simp,?_⟩
        change Metric.infDist (-1) (closure (S 0))≤0
        rw [hleft,Metric.infDist_zero_of_mem (show (-1:ℝ)∈Iic (2*r^3) from by apply mem_Iic.mpr; nlinarith [pow_nonneg hr.le 3])]
      · apply mem_iUnion₂.mpr; refine ⟨2,by simp,?_⟩
        change Metric.infDist 1 (closure (S 2))≤0
        rw [hright,Metric.infDist_zero_of_mem (show (1:ℝ)∈Ici (-2*r^3) from by apply mem_Ici.mpr; nlinarith [pow_nonneg hr.le 3])]
    · apply Real.sInf_nonneg
      rintro _ ⟨T,hT,_,rfl⟩
      apply Real.sSup_nonneg
      rintro _ ⟨x,_,rfl⟩
      exact menuPointErr_nonneg _ _ _ _
  have hR1 : W_R f K 1=1-2*r^3 := (hW.1 1 le_rfl).trans h1
  have hR2 : W_R f K 2=0 := (hW.1 2 (by decide)).trans h2
  have hRM1:=W_M_eq_W_R_of_stableCore_eq_robustLocus f hM hK hne (j:=1) le_rfl
  have hRM2:=W_M_eq_W_R_of_stableCore_eq_robustLocus f hM hK hne (j:=2) (by decide)
  have hRM := W_eq_of_mutual_domination (fun c=>f '' componentSet f c) (fun c=>f '' stableComponentSet f c) hK hne
    (fun c=>(componentSet_nonempty f c).image f) (fun c=>(stableComponentSet_nonempty f c).image f)
    (by intro c
        obtain ⟨d,hd,_⟩:=connected_subset_stableCore_subset_component f (isConnected_componentSet f c)
          ((componentSet_subset_robustLocus f c).trans (robustLocus_subset_stableCore f))
        exact ⟨d,closure_mono (image_mono hd)⟩)
    (by intro c
        have hs : stableComponentSet f c⊆robustLocus f := hM ▸ stableComponentSet_subset_stableCore f c
        obtain ⟨d,hd⟩:=connected_subset_robustLocus_subset_component f (isConnected_stableComponentSet f c) hs
        exact ⟨d,closure_mono (image_mono hd)⟩)
  have hRinf : W_inf_R f K=0 := hW.2.trans hinf
  exact ⟨hM,hRM1.symm,hRM1.symm.trans hR1,hRM2.symm.trans hR2,hR2,hRM.2.symm.trans hRinf,hRinf⟩
#print axioms cubic_actual_stable_two
end StructureCompetition
