import AllPairLinks
import GivenGerms
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem physical_pair_links (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i,Example.R true (f i)=0) (fb:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ U:Fin 35→Set Raw45, (∀ t,IsOpen (U t) ∧ baseR∈U t) ∧
    ∀ᶠ r in 𝓝 (0:ℝ), 0<r→∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧
      {x:Slice3 | radiusSq x=r^2 ∧ slice x∈jointImage u (labels3 a) (U a) ∧
                    slice x∈jointImage u (labels3 b) (U b)}={p,q} := by
  obtain ⟨U,H,ac,eg,pat⟩:=germ_rank_35_given f u fm fr fb ha h0
  let h:Fin 35→Slice3→ℝ:=fun t=>H t ∘ slice
  have AA(t:Fin 35):AnalyticAt ℝ (h t) 0 := by
    apply AnalyticAt.comp _ slice_analytic
    rw [slice_start];exact (ac t).2.2.2
  have ZZ(t:Fin 35): h t 0=0 := by change H t (slice 0)=0;rw [slice_start];exact (ac t).2.2.1
  have pp:rankPattern (fun t=>gradient (h t)):=by
    simpa only [h,fun t=>slice_wall_gradient (H t) (ac t).2.2.2] using pat
  have ts:Tendsto slice (𝓝 0) (𝓝 (targetOf baseR)):=by rw [←slice_start];exact slice_analytic.continuousAt.tendsto
  have eq:∀ᶠ x in 𝓝 (0:Slice3),∀ t,slice x∈jointImage u (labels3 t) (U t) ↔ h t x=0 :=
    Filter.eventually_all.mpr fun t=>ts.eventually (eg t)
  refine ⟨U,fun t=>⟨(ac t).1,(ac t).2.1⟩,?_⟩
  filter_upwards [links_595 h AA ZZ pp,sphere_in _ eq] with r link es
  intro hr a b ab
  obtain ⟨p,q,pq,se⟩:=link hr a b ab
  refine ⟨p,q,pq,Eq.trans ?_ se⟩
  ext x
  simp only [mem_ofPred_eq]
  exact and_congr_right fun rr=>and_congr (es x rr a) (es x rr b)
#print axioms physical_pair_links
end
end Chapter10.WeakJacobian.Paper.Pert
