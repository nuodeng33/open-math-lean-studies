import AllTransverse
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
def physicalCircleArrangement (u:Fin 7→Raw45→ℝ) (U:Fin 35→Set Raw45) (h:Fin 35→Slice3→ℝ) (r:ℝ):Prop :=
  (∀ t, physicalWallSet u U t r=wallSet (h t) r ∧ Nonempty (circleSet r ≃ₜ physicalWallSet u U t r)) ∧
  (∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ physicalWallSet u U a r∩physicalWallSet u U b r={p,q}) ∧
  (∀ a b:Fin 35,a<b→∀ x∈physicalWallSet u U a r∩physicalWallSet u U b r,analyticCross (h a) (h b) x) ∧
  (∀ a b c:Fin 35,a<b→b<c→eligible a b c→
      physicalWallSet u U a r∩physicalWallSet u U b r∩physicalWallSet u U c r=∅)
theorem actual_sphere_geometry (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i,Example.R true (f i)=0) (fb:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ (U:Fin 35→Set Raw45) (h:Fin 35→Slice3→ℝ), (∀ t,IsOpen (U t) ∧ baseR∈U t) ∧
      (∀ t, ∀ᶠ x in 𝓝 (0:Slice3), slice x∈jointImage u (labels3 t) (U t) ↔ h t x=0) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), 0<r→physicalCircleArrangement u U h r := by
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
  refine ⟨U,h,fun t=>⟨(ac t).1,(ac t).2.1⟩,fun t=>ts.eventually (eg t),?_⟩
  filter_upwards [all_wall_circles h AA ZZ pp,links_595 h AA ZZ pp,sphere_in _ eq,
    sphere_in _ (transverse_all_pairs h AA ZZ pp),sphere_in _ (isolated_6405 h AA ZZ pp)] with r circ pair es tr iso
  intro hr
  have se(t:Fin 35):physicalWallSet u U t r=wallSet (h t) r :=by ext x;exact and_congr_right fun rr=>es x rr t
  have nozero (x:Slice3)(rad:radiusSq x=r^2):x≠0:=by rintro rfl;simp [radiusSq] at rad;exact (sq_pos_of_pos hr).ne rad
  refine ⟨fun t=>⟨se t,by rw [se];exact circ t⟩,?_,?_,?_⟩
  · intro a b ab
    obtain ⟨p,q,ne,ze⟩:=pair hr a b ab
    refine ⟨p,q,ne,Eq.trans ?_ ze⟩
    rw [se,se];ext x
    change ((radiusSq x=r^2 ∧ h a x=0) ∧ radiusSq x=r^2 ∧ h b x=0) ↔ _
    simp only [mem_ofPred_eq];tauto
  · intro a b ab x hx
    rw [se,se] at hx
    exact tr x hx.1.1 (nozero x hx.1.1) a b ab hx.1.2 hx.2.2
  · intro a b c ab bc he
    rw [se,se,se,eq_empty_iff_forall_notMem]
    intro x hx
    exact nozero x hx.1.1.1 ((iso x hx.1.1.1 a b c ab bc he).mp ⟨hx.1.1.2,hx.1.2.2,hx.2.2⟩)
#print axioms actual_sphere_geometry
end
end Chapter10.WeakJacobian.Paper.Pert
