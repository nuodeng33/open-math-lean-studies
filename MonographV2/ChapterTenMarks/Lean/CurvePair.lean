import CurveLink
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
noncomputable section
theorem two_radial_params (g:ℝ→Slice3) (ha:AnalyticAt ℝ g 0) (gz:g 0=0) (v:deriv g 0≠0)
    (T:Set ℝ) (tmem:T∈𝓝 (0:ℝ)) :
    ∃ U:Set ℝ, IsOpen U ∧ 0∈U ∧ U⊆T ∧
      ∀ᶠ r in 𝓝 (0:ℝ), 0<r → ∃ a b:ℝ, a≠b ∧ {t∈U | radiusSq (g t)=r^2}={a,b} := by
  obtain ⟨C,cs,cz,_,ac,eq⟩:=radial_curve_chart g ha gz v
  have H:(T∩C.source∩{t | radiusSq (g t)=(C t)^2})∈𝓝 (0:ℝ) :=
    Filter.inter_mem (Filter.inter_mem tmem (C.open_source.mem_nhds cs)) eq
  obtain ⟨U,HU,Uopen,uz⟩:=mem_nhds_iff.mp H
  have uT:U⊆T:=fun _ ht=>(HU ht).1.1
  have us:U⊆C.source:=fun _ ht=>(HU ht).1.2
  have ue {t:ℝ} (ht:t∈U): radiusSq (g t)=(C t)^2 := (HU ht).2
  have z':C.symm (0:ℝ)=0 := by simpa only [cz] using C.left_inv cs
  have zt:(0:ℝ)∈C.target := by simpa only [cz] using C.map_source cs
  have covered : ∀ᶠ r in 𝓝 (0:ℝ), C.symm r∈U ∧ r∈C.target := by
    have e:=ac.continuousAt.eventually (Uopen.mem_nhds (by rwa [z'] : C.symm (0:ℝ)∈U))
    exact e.and (C.open_target.mem_nhds zt)
  have neg : Tendsto (fun x:ℝ=>-x) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  refine ⟨U,Uopen,uz,uT,?_⟩
  filter_upwards [covered,neg.eventually covered] with r hrp hrm
  intro hr
  have m: C (C.symm (-r))= -r := C.right_inv hrm.2
  have p: C (C.symm r)=r := C.right_inv hrp.2
  refine ⟨C.symm r,C.symm (-r),fun hh=>?_,?_⟩
  · have := congrArg C hh
    rw [p,m] at this; linarith
  · ext x
    simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨hx,h⟩
      rw [ue hx] at h
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e|e
      · exact Or.inl (C.injOn (us hx) (us hrp.1) (e.trans p.symm))
      · exact Or.inr (C.injOn (us hx) (us hrm.1) (e.trans m.symm))
    · rintro (rfl|rfl)
      · exact ⟨hrp.1, (ue hrp.1).trans (congrArg (·^2) p)⟩
      · exact ⟨hrm.1,by rw [ue hrm.1,m,neg_sq]⟩
#print axioms two_radial_params
end
end Chapter10.WeakJacobian.Paper.Pert
