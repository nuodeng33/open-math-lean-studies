import SurfaceMorse
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Module
noncomputable section
def planeE (k:Fin 3):Plane→L[ℝ]Slice3:=planeLin (basisVec (k+1)) (basisVec (k+2))
def planeP (k:Fin 3):Slice3→L[ℝ]Plane:=
  (ContinuousLinearMap.proj (R:=ℝ) (k+1)).prod (ContinuousLinearMap.proj (R:=ℝ) (k+2))
theorem planePE (k:Fin 3) (z:Plane):planeP k (planeE k z)=z:=by
  fin_cases k <;> ext <;> simp [planeP,planeE,planeLin,basisVec]
theorem planeE_zero (k:Fin 3) (z:Plane):planeE k z k=0:=by
  fin_cases k <;> simp [planeE,planeLin,basisVec]
theorem planeEP (k:Fin 3) (x:Slice3) (h:x k=0):planeE k (planeP k x)=x:=by
  funext i
  fin_cases k <;> fin_cases i <;> simp_all [planeP,planeE,planeLin,basisVec]
theorem wall_radial_coordinates (C:OpenPartialHomeomorph Slice3 Slice3) (cs:(0:Slice3)∈C.source)
    (cz:C 0=0) (ca:AnalyticAt ℝ C 0) (ia:AnalyticAt ℝ C.symm 0) (k:Fin 3) :
    ∃ (F:Plane→Slice3) (G:Slice3→Plane), F 0=0 ∧ G 0=0 ∧
    AnalyticAt ℝ F 0 ∧ AnalyticAt ℝ G 0 ∧
    (∀ᶠ z in 𝓝 (0:Plane),G (F z)=z ∧ radiusSq (F z)=radius2 z ∧ C (F z) k=0) ∧
    (∀ᶠ x in 𝓝 (0:Slice3),C x k=0→F (G x)=x ∧ radius2 (G x)=radiusSq x) := by
  let E:=planeE k
  let P:=planeP k
  have ct:(0:Slice3)∈C.target:=by simpa only [cz] using C.map_source cs
  have iz:C.symm 0=0:=by simpa only [cz] using C.left_inv cs
  let g:=C.symm ∘ E
  have gz:g 0=0:=by simp only [g,Function.comp_apply,map_zero,iz]
  have ag:AnalyticAt ℝ g 0:=(show AnalyticAt ℝ C.symm (E 0) by rwa [map_zero]).comp (E.analyticAt 0)
  have ET:{z:Plane | E z∈C.target}∈𝓝 (0:Plane):=
    E.continuous.continuousAt.eventually (C.open_target.mem_nhds (by rwa [map_zero]))
  have ge : (C ∘ g) =ᶠ[𝓝 (0:Plane)] E := Filter.Eventually.mono ET (fun _ ht=>C.right_inv ht)
  have inj:Function.Injective (fderiv ℝ g 0) := by
    have ca':DifferentiableAt ℝ C (g 0):=by rw [gz];exact ca.differentiableAt
    have eqd:=ge.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp _ ca' ag.differentiableAt,E.fderiv] at eqd
    intro x y eq
    have hxy:E x=E y := by rw [←eqd];exact congrArg (fderiv ℝ C (g 0)) eq
    simpa only [E,planePE] using congrArg (planeP k) hxy
  obtain ⟨D,ds,dz,da,di,rad⟩:=surface_radial_chart g ag gz inj
  have dt:(0:Plane)∈D.target:=by simpa only [dz] using D.map_source ds
  have dj:D.symm 0=0:=by simpa only [dz] using D.left_inv ds
  let F:=g ∘ D.symm
  let q:=P ∘ C
  let G:=D ∘ q
  have Fz:F 0=0:=by simp [F,dj,gz]
  have qz:q 0=0:=by simp [q,cz]
  have Gz:G 0=0:=by simp [G,qz,dz]
  have Fa:AnalyticAt ℝ F 0:=(show AnalyticAt ℝ g (D.symm 0) by rwa [dj]).comp di
  have qa:AnalyticAt ℝ q 0:=(P.analyticAt (C 0)).comp ca
  have Ga:AnalyticAt ℝ G 0:=(show AnalyticAt ℝ D (q 0) by rwa [qz]).comp qa
  have td:Tendsto D.symm (𝓝 0) (𝓝 (0:Plane)):=by simpa only [dj] using di.continuousAt.tendsto
  have tq:Tendsto q (𝓝 0) (𝓝 (0:Plane)):=by rw [←qz];exact qa.continuousAt.tendsto
  refine ⟨F,G,Fz,Gz,Fa,Ga,?_,?_⟩
  · filter_upwards [D.open_target.mem_nhds dt,td.eventually rad,td.eventually ge] with z zt rs hs
    have ds':D (D.symm z)=z:=D.right_inv zt
    have ce:C (F z)=E (D.symm z):=hs
    refine ⟨?_,by simpa only [F,Function.comp_apply,ds'] using rs,?_⟩
    · change D (P (C (F z)))=z
      rw [ce];exact (congrArg D (planePE k (D.symm z))).trans ds'
    · rw [ce];exact planeE_zero _ _
  · filter_upwards [C.open_source.mem_nhds cs,tq.eventually (D.open_source.mem_nhds ds),tq.eventually rad] with x xs qd rs
    intro hx
    have eq:g (q x)=x:=by change C.symm (planeE k (planeP k (C x)))=x;rw [planeEP k (C x) hx,C.left_inv xs]
    refine ⟨?_,?_⟩
    · change g (D.symm (D (q x)))=x;rw [D.left_inv qd,eq]
    · change radius2 (D (q x))=radiusSq x;rw [←rs,eq]
#print axioms wall_radial_coordinates
end
end Chapter10.WeakJacobian.Paper.Pert
