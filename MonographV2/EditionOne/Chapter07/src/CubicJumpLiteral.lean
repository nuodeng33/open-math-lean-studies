module
public import CubicActualComplete
@[expose] public section
noncomputable section
open Set Filter Topology
namespace StructureCompetition

/-- The literal zero endpoint of published §7.5.1 for the actual cubic map. -/
theorem cubic_zero_stable_error {K:Set ℝ}(hK:IsCompact K)(hne:K.Nonempty){j:ℕ}(hj:1≤j) :
    let f:ℝ→ℝ:=fun t=>t^3
    stableCore f=robustLocus f ∧ W_R f K j=0 ∧ W_M f K j=0 ∧ W_inf_R f K=0 ∧ W_inf_M f K=0 := by
  intro f
  have hO : openLocus f=univ:=cubic_zero_robustLocus.1
  have hR : robustLocus f=univ:=cubic_zero_robustLocus.2
  have hM : stableCore f=robustLocus f := Subset.antisymm (hR.symm ▸ hO ▸ stableCore_subset_openLocus f) (robustLocus_subset_stableCore f)
  obtain ⟨c,hc⟩:=connected_subset_robustLocus_subset_component f (isConnected_univ : IsConnected (univ:Set ℝ)) (by rw [hR])
  have hC : componentSet f c=univ:=Subset.antisymm (subset_univ _) hc
  let _ : Nonempty (ConnectedComponents (robustLocus f)):=⟨c⟩
  let _ : Nonempty (ConnectedComponents (stableCore f)):=hM.symm ▸ inferInstance
  have hs : Function.Surjective f := by simpa [f] using cubic_surjective 0
  have hfull : f '' componentSet f c=univ := by rw [hC,image_univ,hs.range_eq]
  have h1 : W_R f K j=0 := by
    unfold W_R
    let S:=fun c=>f '' componentSet f c
    change W S K j=0
    apply le_antisymm
    · refine (W_le_menuErr S hK hne {c} (Finset.singleton_nonempty c) (by simpa using hj)).trans ?_
      rw [menuErr_le_iff S hne {c} (Finset.singleton_nonempty c) 0 hK]
      intro x hx
      rw [menuPointErr,Finset.inf'_singleton,strategyErr,closedAttainable]
      change Metric.infDist x (closure (f '' componentSet f c))≤0
      rw [hfull,closure_univ]
      exact (Metric.infDist_zero_of_mem (mem_univ x)).le
    · apply Real.sInf_nonneg
      rintro _ ⟨T,hT,_,rfl⟩
      apply Real.sSup_nonneg
      rintro _ ⟨x,_,rfl⟩
      exact menuPointErr_nonneg _ _ _ _
  have hr:W_inf_R f K=0:=by
    rw [W_inf_R_eq_target f K (by rw [hR,image_univ]),W_inf_target,hs.range_eq,closure_univ]
    apply le_antisymm (csSup_le (hne.image _) ?_) (Real.sSup_nonneg ?_)
    · rintro _ ⟨x,_,rfl⟩; exact (Metric.infDist_zero_of_mem (mem_univ x)).le
    · rintro _ ⟨x,_,rfl⟩; exact Metric.infDist_nonneg
  have hm:W_inf_M f K=0:=by
    rw [W_inf_M_eq_target f K (by rw [hM,hR,image_univ]),W_inf_target,hs.range_eq,closure_univ]
    apply le_antisymm (csSup_le (hne.image _) ?_) (Real.sSup_nonneg ?_)
    · rintro _ ⟨x,_,rfl⟩; exact (Metric.infDist_zero_of_mem (mem_univ x)).le
    · rintro _ ⟨x,_,rfl⟩; exact Metric.infDist_nonneg
  exact ⟨hM,h1,(W_M_eq_W_R_of_stableCore_eq_robustLocus f hM hK hne hj).symm.trans h1,hr,hm⟩

/-- The actual error tends to one from the positive parameter side. -/
theorem cubic_stable_jump_limit :
    Tendsto (fun a:ℝ=>W_M (fun t:ℝ=>t^3-a*t) ({-1,1}:Set ℝ) 1) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have h0 : ContinuousAt (fun a:ℝ=>1-2*(Real.sqrt (a/3))^3) 0 := by fun_prop
  have h1 : Tendsto (fun a:ℝ=>1-2*(Real.sqrt (a/3))^3) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h := h0.continuousWithinAt (s:=Ioi 0)
    change Tendsto (fun a:ℝ=>1-2*(Real.sqrt (a/3))^3) (nhdsWithin 0 (Ioi 0)) (nhds (1-2*(Real.sqrt (0/3))^3)) at h
    convert h using 1; norm_num
  apply h1.congr' 
  have hsmall : ∀ᶠ a : ℝ in nhdsWithin 0 (Ioi 0), a∈Iio 1 := nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hsmall] with a ha hb
  exact (cubic_actual_stable_two (mem_Ioi.mp ha) (mem_Iio.mp hb)).2.2.1.symm
#print axioms cubic_zero_stable_error
#print axioms cubic_stable_jump_limit
end StructureCompetition
