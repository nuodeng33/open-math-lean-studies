import PhysicalWallCircles
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
noncomputable section
theorem diffeo_deriv_near (C:OpenPartialHomeomorph ℝ ℝ) (cs:(0:ℝ)∈C.source) (cz:C 0=0)
     (ca:AnalyticAt ℝ C 0) (ia:AnalyticAt ℝ C.symm 0):
    ∀ᶠ t in 𝓝 (0:ℝ),deriv C t≠0 := by
  have te:Tendsto C (𝓝 (0:ℝ)) (𝓝 0):=by simpa only [cz] using ca.continuousAt.tendsto
  filter_upwards [C.open_source.mem_nhds cs,ca.eventually_analyticAt,te.eventually ia.eventually_analyticAt] with t ht atc ati
  have idloc: C.symm ∘ C =ᶠ[𝓝 t] id :=Filter.Eventually.mono (C.open_source.mem_nhds ht) (fun _ hx=>C.left_inv hx)
  have ed:=idloc.deriv_eq
  rw [deriv_comp t ati.differentiableAt atc.differentiableAt,deriv_id] at ed
  intro hz;rw [hz,mul_zero] at ed;exact zero_ne_one ed
theorem radius_derivative_nonzero (g:ℝ→Slice3) (ha:AnalyticAt ℝ g 0) (gz:g 0=0) (v:deriv g 0≠0) :
    ∀ᶠ t in 𝓝 (0:ℝ),t≠0→deriv (fun z=>radiusSq (g z)) t≠0 := by
  obtain ⟨C,cs,cz,ca,ia,eq⟩:=radial_curve_chart g ha gz v
  filter_upwards [C.open_source.mem_nhds cs,ca.eventually_analyticAt,diffeo_deriv_near C cs cz ca ia,eventually_eventually_nhds.mpr eq] with t ht atc nder he
  intro nz
  have n:C t≠0:=fun h=>nz (C.injOn ht cs (h.trans cz.symm))
  have d:=atc.differentiableAt.hasDerivAt.fun_pow 2
  have eqd:=d.congr_of_eventuallyEq (show (fun z=>radiusSq (g z)) =ᶠ[𝓝 t] (fun z=>C z^2) from he)
  rw [eqd.deriv]
  simp [n,nder]
theorem chart_axis_tangent (C:OpenPartialHomeomorph Slice3 Slice3) (cs:(0:Slice3)∈C.source)
    (cz:C 0=0) (ca:AnalyticAt ℝ C 0) (ia:AnalyticAt ℝ C.symm 0) (k:Fin 3) :
    ∀ᶠ t in 𝓝 (0:ℝ),t≠0→deriv (fun z=>radiusSq (C.symm (axisMap k z))) t≠0 := by
  let B:=axisMap k
  have bz:B 0=0:=zero_smul _ _
  have ba:AnalyticAt ℝ B 0 := analyticAt_id.smul analyticAt_const
  have ct:(0:Slice3)∈C.target:=by simpa only [cz] using C.map_source cs
  have iz:C.symm 0=0:=by simpa only [cz] using C.left_inv cs
  let g:=C.symm ∘ B
  have gz:g 0=0:=by simp only [g,Function.comp_apply,bz,iz]
  have ag:AnalyticAt ℝ g 0:=(show AnalyticAt ℝ C.symm (B 0) by rwa [bz]).comp ba
  have BT:{t:ℝ | B t∈C.target}∈𝓝 (0:ℝ):=ba.continuousAt.eventually (C.open_target.mem_nhds (bz ▸ ct))
  have ge : (fun t=>C (g t)) =ᶠ[𝓝 (0:ℝ)] B := Filter.Eventually.mono BT fun _ ht => C.right_inv ht
  apply radius_derivative_nonzero g ag gz
  intro hn
  have hG : HasDerivAt g (0:Slice3) 0 := hn ▸ ag.differentiableAt.hasDerivAt
  have ca':DifferentiableAt ℝ C (g 0) := by rw [gz];exact ca.differentiableAt
  have hC:=ca'.hasFDerivAt.comp_hasDerivAt 0 hG
  have hB : HasDerivAt B (0:Slice3) 0 := by simpa only [map_zero] using hC.congr_of_eventuallyEq ge.symm
  let proj:= (ContinuousLinearMap.proj (R:=ℝ) k : Slice3→L[ℝ]ℝ)
  have hp:=proj.hasFDerivAt.comp_hasDerivAt 0 hB
  have e : (proj ∘ B)=(fun x:ℝ=>x) := by funext t; change axisMap k t k=t; simp [axis_at]
  rw [e,map_zero] at hp
  have :=hp.unique (hasDerivAt_id' (0:ℝ))
  norm_num at this
#print axioms chart_axis_tangent
end
end Chapter10.WeakJacobian.Paper.Pert
