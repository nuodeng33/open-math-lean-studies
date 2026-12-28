import SurfaceCircles
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
theorem wall_extends (t:Fin 35):∃ a b c:Fin 35,a<b ∧ b<c ∧ eligible a b c ∧ (t=a ∨ t=b ∨ t=c) := by
  revert t;decide +kernel
def wallSet (h:Slice3→ℝ) (r:ℝ):Set Slice3:={x|radiusSq x=r^2 ∧ h x=0}
theorem all_wall_circles (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t:Fin 35, Nonempty ((circleSet r) ≃ₜ (wallSet (h t) r)) := by
  apply Filter.eventually_all.mpr
  intro t
  obtain ⟨a,b,c,ab,bc,el,ts⟩:=wall_extends t
  obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat a b c ab bc el
  have ca:AnalyticAt ℝ C 0:=by rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![a,b,c] i))
  obtain ⟨k,e⟩:∃ k:Fin 3, (fun x:Slice3=>C x k)=h t:= by
    rcases ts with rfl|rfl|rfl
    · exact ⟨0,by rw [ce];rfl⟩
    · exact ⟨1,by rw [ce];rfl⟩
    · exact ⟨2,by rw [ce];rfl⟩
  filter_upwards [wall_circle C cs cz ca ia k] with r hr
  have se:chartSet C k r=wallSet (h t) r:=by ext x; change (_ ∧ (fun x:Slice3=>C x k) x=0) ↔ _;rw [e];rfl
  rwa [←se]
def physicalWallSet (u:Fin 7→Raw45→ℝ) (U:Fin 35→Set Raw45) (t:Fin 35) (r:ℝ):Set Slice3:=
    {x | radiusSq x=r^2 ∧ slice x∈jointImage u (labels3 t) (U t)}
theorem physical_circle_links (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (fm:StrictMono f)
    (fr:∀ i,Example.R true (f i)=0) (fb:∀ i,(rootBox i).holds (f i))
    (ha:∀ i, AnalyticAt ℝ (u i) baseR) (h0:∀ i,u i baseR=f i) :
    ∃ U:Fin 35→Set Raw45, (∀ t,IsOpen (U t) ∧ baseR∈U t) ∧
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ t:Fin 35, Nonempty ((circleSet r) ≃ₜ (physicalWallSet u U t r)) := by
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
  filter_upwards [all_wall_circles h AA ZZ pp,sphere_in _ eq] with r circles es
  intro t
  have se:physicalWallSet u U t r=wallSet (h t) r:=by
    ext x;exact and_congr_right fun rr=>es x rr t
  rw [se];exact circles t
#print axioms physical_circle_links
end
end Chapter10.WeakJacobian.Paper.Pert
