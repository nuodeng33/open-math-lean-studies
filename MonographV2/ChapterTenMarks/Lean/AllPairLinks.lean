import ChartLink
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber
noncomputable section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
theorem pair_extends (a b:Fin 35) : a<b→∃ d:Fin 35,
    (b<d ∧ eligible a b d) ∨ (a<d ∧ d<b ∧ eligible a d b) ∨ (d<a ∧ eligible d a b) := by
  revert a b;decide +kernel
theorem pair_coordinate (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) (a b:Fin 35) (ab:a<b):
    ∃ (C:OpenPartialHomeomorph Slice3 Slice3) (k:Fin 3), (0:Slice3)∈C.source ∧ C 0=0 ∧
    AnalyticAt ℝ C 0 ∧ AnalyticAt ℝ C.symm 0 ∧
    ∀ x:Slice3, (∀ i:Fin 3,i≠k→C x i=0) ↔ h a x=0 ∧ h b x=0 := by
  obtain ⟨d,hd⟩:=pair_extends a b ab
  rcases hd with ⟨bd,el⟩|⟨ad,db,el⟩|⟨da,el⟩
  · obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat a b d ab bd el
    refine ⟨C,2,cs,cz,?_,ia,?_⟩
    · rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![a,b,d] i))
    · intro x;rw [ce];constructor
      · intro z;exact ⟨z 0 (by decide),z 1 (by decide)⟩
      · rintro ⟨ha,hb⟩ i hi
        fin_cases i <;> first | exact ha | exact hb | exact (hi rfl).elim
  · obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat a d b ad db el
    refine ⟨C,1,cs,cz,?_,ia,?_⟩
    · rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![a,d,b] i))
    · intro x;rw [ce];constructor
      · intro z;exact ⟨z 0 (by decide),z 2 (by decide)⟩
      · rintro ⟨ha,hb⟩ i hi
        fin_cases i <;> first | exact ha | exact hb | exact (hi rfl).elim
  · obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat d a b da ab el
    refine ⟨C,0,cs,cz,?_,ia,?_⟩
    · rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![d,a,b] i))
    · intro x;rw [ce];constructor
      · intro z;exact ⟨z 1 (by decide),z 2 (by decide)⟩
      · rintro ⟨ha,hb⟩ i hi
        fin_cases i <;> first | exact ha | exact hb | exact (hi rfl).elim
theorem links_595 (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0<r → ∀ a b:Fin 35, a<b → ∃ p q:Slice3, p≠q ∧
      {x:Slice3 | radiusSq x=r^2 ∧ h a x=0 ∧ h b x=0}={p,q} := by
  have each (a b:Fin 35): ∀ᶠ r in 𝓝 (0:ℝ), 0<r→a<b→∃ p q:Slice3,p≠q ∧
      {x:Slice3 | radiusSq x=r^2 ∧ h a x=0 ∧ h b x=0}={p,q} := by
    by_cases ab:a<b
    · obtain ⟨C,k,cs,cz,ca,ia,he⟩:=pair_coordinate h A Z pat a b ab
      filter_upwards [chart_pair_link C cs cz ca ia k] with r tr
      intro hr _
      obtain ⟨p,q,pq,E⟩:=tr hr
      exact ⟨p,q,pq,by simpa only [he] using E⟩
    · exact .of_forall fun _ _ hab=>(ab hab).elim
  have batch:=Filter.eventually_all.mpr (fun a=>Filter.eventually_all.mpr (each a))
  filter_upwards [batch] with r hr
  exact fun pos a b=>hr a b pos
#print axioms links_595
end
end Chapter10.WeakJacobian.Paper.Pert
