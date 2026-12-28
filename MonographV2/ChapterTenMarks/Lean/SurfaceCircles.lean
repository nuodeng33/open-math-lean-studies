import SurfaceWallChart
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Module
noncomputable section
theorem circle_in (U:Set Plane) (h:U∈𝓝 (0:Plane)) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z:Plane, radius2 z=r^2→z∈U := by
  obtain ⟨d,hd,db⟩:=Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with r hr
  intro z hz
  apply db
  rw [Metric.mem_ball,dist_zero_right]
  rw [Metric.mem_ball,dist_zero_right] at hr
  apply lt_of_le_of_lt _ hr
  rw [Prod.norm_def,max_le_iff]
  change z.1^2+z.2^2=r^2 at hz
  exact ⟨sq_le_sq.mp (by linarith [sq_nonneg z.2]),sq_le_sq.mp (by linarith [sq_nonneg z.1])⟩
def circleSet (r:ℝ):Set Plane :={z|radius2 z=r^2}
def chartSet (C:Slice3→Slice3) (k:Fin 3) (r:ℝ):Set Slice3:={x|radiusSq x=r^2 ∧ C x k=0}
theorem wall_circle (C:OpenPartialHomeomorph Slice3 Slice3) (cs:(0:Slice3)∈C.source)
    (cz:C 0=0) (ca:AnalyticAt ℝ C 0) (ia:AnalyticAt ℝ C.symm 0) (k:Fin 3) :
    ∀ᶠ r in 𝓝 (0:ℝ), Nonempty ((circleSet r) ≃ₜ (chartSet C k r)) := by
  obtain ⟨F,G,_,_,Fa,Ga,fg,gf⟩:=wall_radial_coordinates C cs cz ca ia k
  have e1:=circle_in _ (Filter.inter_mem fg Fa.eventually_analyticAt)
  have e2:=sphere_in _ (Filter.inter_mem gf Ga.eventually_analyticAt)
  filter_upwards [e1,e2] with r e1 e2
  have fr (z:circleSet r) : G (F z)=z ∧ radiusSq (F z)=r^2 ∧ C (F z) k=0 ∧ ContinuousAt F z :=by
    obtain ⟨⟨eq,rs,ze⟩,ha⟩:=e1 z z.property
    exact ⟨eq,rs.trans z.property,ze,ha.continuousAt⟩
  have gr (x:chartSet C k r) : F (G x)=x ∧ radius2 (G x)=r^2 ∧ ContinuousAt G x :=by
    obtain ⟨gg,ha⟩:=e2 x x.property.1
    obtain ⟨eq,rs⟩:=gg x.property.2
    exact ⟨eq,rs.trans x.property.1,ha.continuousAt⟩
  let φ (z:circleSet r):chartSet C k r:=⟨F z,(fr z).2.1,(fr z).2.2.1⟩
  let ψ (x:chartSet C k r):circleSet r:=⟨G x,(gr x).2.1⟩
  refine ⟨⟨⟨φ,ψ,fun z=>Subtype.ext (fr z).1,fun x=>Subtype.ext (gr x).1⟩,?_,?_⟩⟩
  · exact Continuous.subtype_mk (continuous_iff_continuousAt.mpr (fun z=>(fr z).2.2.2.comp continuous_subtypeVal.continuousAt)) _
  · exact Continuous.subtype_mk (continuous_iff_continuousAt.mpr (fun x=>(gr x).2.2.comp continuous_subtypeVal.continuousAt)) _
#print axioms wall_circle
end
end Chapter10.WeakJacobian.Paper.Pert
