import LongitudeRadial
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
theorem wallRad_uniform_inverse (A B:Plane→ℝ) (aA:AnalyticAt ℝ A 0) (aB:AnalyticAt ℝ B 0):
  ∃ d:ℝ, 0<d ∧ ∀ (r : ℝ), 0 < r → r < d → ∃ τ:circleSet 1→ℝ,Continuous τ ∧
   (∀ z,0<τ z ∧ τ z≤r ∧ wallRad A B (τ z,z.val)=r ∧ ContinuousAt (wallSlope A B) (τ z,z.val)) ∧
   (∀ z:circleSet 1,∀ t∈Icc 0 d,wallRad A B (t,z.val)=r→t=τ z) :=by
  obtain ⟨e,he,ep⟩:=Metric.mem_nhds_iff.mp (wallRad_positive_germ A B aA aB)
  let d:=e/2
  have dp:0<d:=half_pos he
  have localR (z:circleSet 1) (t:ℝ) (ht:t∈Icc 0 d):ContinuousAt (wallRad A B) (t,z.val) ∧
     0<deriv (fun w:ℝ=>wallRad A B (w,z.val)) t ∧ ContinuousAt (wallSlope A B) (t,z.val) :=by
    apply ep _ z.val z.property
    rw[Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self he)
  have c (z:circleSet 1):ContinuousOn (fun t:ℝ=>wallRad A B (t,z.val)) (Icc 0 d):= fun t ht=>
    ((localR z t ht).1.comp (f := fun w:ℝ=>(w,z.val)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have m (z:circleSet 1):StrictMonoOn (fun t:ℝ=>wallRad A B (t,z.val)) (Icc 0 d):=
    strictMonoOn_of_deriv_pos (convex_Icc ..) (c z) fun t ht=>(localR z t (interior_subset ht)).2.1
  refine ⟨d,dp,?_⟩
  intro r hr rd
  have radge (t:ℝ)(hn:0≤t)(z:circleSet 1):t≤wallRad A B (t,z.val):= by
    exact le_mul_of_one_le_right hn (wallScale_ge_one ..)
  have ex (z:circleSet 1): ∃ t:Icc 0 d,wallRad A B (t.val,z.val)=r:=by
    obtain ⟨t,ht,rt⟩:=intermediate_value_Icc dp.le (c z) (show r∈Icc (wallRad A B (0,z.val)) (wallRad A B (d,z.val)) from ⟨by simpa[wallRad] using hr.le,rd.le.trans (radge d dp.le z)⟩)
    exact ⟨⟨t,ht⟩,rt⟩
  choose τ hτ using ex
  have uniq (z:circleSet 1) (t:ℝ)(ht:t∈Icc 0 d) (hr':wallRad A B (t,z.val)=r):t=(τ z).val:=
    (m z).injOn ht (τ z).property (hr'.trans (hτ z).symm)
  have cont:Continuous τ:=by
    apply continuous_of_isClosed_graph
    let F (q:circleSet 1×(Icc 0 d)):=wallRad A B (q.2.val,q.1.val)
    have cf:Continuous F := continuous_iff_continuousAt.mpr (fun q=>(localR q.1 q.2.val q.2.property).1.comp (f := fun q:circleSet 1×(Icc 0 d)=>(q.2.val,q.1.val))
      ((continuous_subtypeVal.comp continuous_snd).continuousAt.prodMk ((continuous_subtypeVal.comp continuous_fst).continuousAt)))
    convert isClosed_eq cf (continuous_const (y:=r)) using 1
    ext q
    change (τ q.1=q.2) ↔ wallRad A B (q.2.val,q.1.val)=r
    exact ⟨fun e=>e ▸ hτ q.1, fun e=>Subtype.ext ((uniq q.1 q.2.val q.2.property e).symm)⟩
  refine ⟨fun z=>(τ z).val,continuous_subtypeVal.comp cont,fun z=>?_,uniq⟩
  have nz:(τ z).val≠0:= by intro e;have :=hτ z;rw[e] at this;simp[wallRad] at this;linarith
  exact ⟨lt_of_le_of_ne (τ z).property.1 nz.symm,((hτ z) ▸ radge (τ z) (τ z).property.1 z),hτ z,(localR z _ (τ z).property).2.2⟩
#print axioms wallRad_uniform_inverse
end
end Chapter10.WeakJacobian.Paper.Pert
