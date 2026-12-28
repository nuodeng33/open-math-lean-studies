import LongitudeInverse
namespace Chapter10.WeakJacobian.Paper.Pert
open Set Filter Topology
noncomputable section
open Classical
def meridianFactor (s:ℝ):ℝ:=Real.sqrt (1+s^2)
def radialFoot (r s:ℝ):ℝ:=r/meridianFactor s
def longitudePoint (r:ℝ) (z:circleSet 1) (s:ℝ):Slice3:=
  ![radialFoot r s*s,radialFoot r s*z.val.1,radialFoot r s*z.val.2]
theorem meridianFactor_pos (s:ℝ):0<meridianFactor s:=Real.sqrt_pos.mpr (by positivity)
theorem meridianFactor_ge_one (s:ℝ):1≤meridianFactor s:= by
  dsimp [meridianFactor];nlinarith[Real.sq_sqrt (show 0≤1+s^2 by positivity),Real.sqrt_nonneg (1+s^2),sq_nonneg s]
theorem radialFoot_bounds (r s:ℝ)(hr:0<r):0<radialFoot r s ∧ radialFoot r s≤r:=
  ⟨div_pos hr (meridianFactor_pos s),div_le_self hr.le (meridianFactor_ge_one s)⟩
theorem longitudePoint_on_sphere (r:ℝ) (z:circleSet 1) (s:ℝ):radiusSq (longitudePoint r z s)=r^2:=by
  have zu:z.val.1^2+z.val.2^2=1^2:=z.property
  have sq:(meridianFactor s)^2=1+s^2:=Real.sq_sqrt (by positivity)
  have den:meridianFactor s≠0:=(meridianFactor_pos s).ne'
  rw [radiusSq,Fin.sum_univ_three]
  change (r / meridianFactor s*s)^2+(r / meridianFactor s*z.val.1)^2+(r / meridianFactor s*z.val.2)^2=r^2
  field_simp
  linear_combination r^2*(zu-sq)
theorem uniform_factor (g A B:Plane→ℝ)
    (eq:∀ᶠ w in 𝓝 (0:Plane),g w=w.1*A w+w.2*B w):
    ∃ d:ℝ,0<d ∧ ∀ t:ℝ,0≤t→t<d→∀ z:circleSet 1,g (t•z.val)=t*wallSlope A B (t,z.val):=by
  have hg:∀ᶠ t in 𝓝 (0:ℝ),∀ z∈circleSet 1,g (t•z)=t*wallSlope A B (t,z):=by
    apply unit_circle_compact.eventually_forall_of_forall_eventually
    intro z _
    have sm:ContinuousAt (fun p:ℝ×Plane=>p.1•p.2) (0,z):=continuous_fst.continuousAt.smul continuous_snd.continuousAt
    have ee:∀ᶠ p:ℝ×Plane in 𝓝 (0,z),g (p.1•p.2)=(p.1•p.2).1*A (p.1•p.2)+(p.1•p.2).2*B (p.1•p.2):=by
      apply sm.eventually (p :=fun w:Plane=> g w=w.1*A w+w.2*B w)
      simpa using eq
    filter_upwards [ee] with p hp
    rw[hp];dsimp [wallSlope];ring
  obtain ⟨d,dp,dh⟩:=Metric.mem_nhds_iff.mp hg
  exact ⟨d,dp,fun t pos lt z=>dh (by simpa[Real.dist_eq,abs_of_nonneg pos] using lt) z.val z.property⟩
theorem longitude_wall_graph (h:Slice3→ℝ) (ha:AnalyticAt ℝ h 0) (hz:h 0=0) (hd:gradient h 0≠0) :
    ∀ᶠ r in 𝓝 (0:ℝ),0<r→∃ G:circleSet 1→ℝ, Continuous G ∧
      ∀ z:circleSet 1,∀ s:ℝ,h (longitudePoint r z s)=0 ↔ s=G z :=by
  obtain ⟨g,ga,gz,ge⟩:=wall_profile h ha hz hd
  obtain ⟨A,B,aA,aB,factors⟩:=wall_scalar_factors g ga gz
  obtain ⟨d,dp,inv⟩:=wallRad_uniform_inverse A B aA aB
  obtain ⟨e,ep,ef⟩:=uniform_factor g A B factors
  filter_upwards [sphere_in _ ge,eventually_lt_nhds dp,eventually_lt_nhds ep] with r ss rd re
  intro hr
  obtain ⟨τ,cont,tinfo,unique⟩:=inv r hr rd
  let G (z:circleSet 1):=wallSlope A B (τ z,z.val)
  have Gcont:Continuous G:=continuous_iff_continuousAt.mpr fun z=>(tinfo z).2.2.2.comp
    (f := fun z:circleSet 1=>(τ z,z.val)) (cont.continuousAt.prodMk continuous_subtypeVal.continuousAt)
  refine ⟨G,Gcont,?_⟩
  intro z s
  let t:=radialFoot r s
  have tb:=radialFoot_bounds r s hr
  have et:t*meridianFactor s=r:=div_mul_cancel₀ _ (meridianFactor_pos s).ne'
  have a:(longitudePoint r z s) 0=t*s:=rfl
  have b:profile (longitudePoint r z s)=t•z.val:=rfl
  rw[ss _ (longitudePoint_on_sphere r z s),a,b,ef t tb.1.le (tb.2.trans_lt re) z]
  constructor
  · intro eq
    have slope:s=wallSlope A B (t,z.val):=mul_left_cancel₀ tb.1.ne' eq
    have rad:wallRad A B (t,z.val)=r:=by change t*meridianFactor (wallSlope A B (t,z.val))=r;rw[←slope,et]
    have un:=unique z t ⟨tb.1.le,tb.2.trans rd.le⟩ rad
    exact slope.trans (congrArg (fun w=>wallSlope A B (w,z.val)) un)
  · intro eq
    have rr:= (tinfo z).2.2.1
    change τ z*meridianFactor (G z)=r at rr
    have ts:t=τ z:= (mul_right_cancel₀ (meridianFactor_pos s).ne') (et.trans (by simpa only [←eq] using rr.symm))
    rw[ts];exact congrArg (τ z * ·) eq
#print axioms longitude_wall_graph
end
end Chapter10.WeakJacobian.Paper.Pert
