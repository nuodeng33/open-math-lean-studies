import FourChartRoot
open Set Filter Topology
namespace MF01.FourBoundary
noncomputable section
theorem quadratic_local_root_near (q : QuadData) (y : ℝ) (hy : 0<y)
    (hq : Qeq q y) (hn : q.1≠0 ∨ q.2.2≠0) :
    ∃ f : QuadData → ℝ, ContinuousAt f q ∧ f q = y ∧
      ∀ᶠ q' in 𝓝 q, ContinuousAt f q' ∧ 0 < f q' ∧ (0 ≤ delta q' → Qeq q' (f q')) := by
  rcases q with ⟨a,z,p⟩
  change a*y^2-z*y-p/2=0 at hq
  change a≠0 ∨ p≠0 at hn
  have hd : delta (a,z,p) = (2*a*y-z)^2 := by
    unfold delta
    dsimp
    linear_combination -4*a*hq
  by_cases ha : a≠0
  · let s := sqSign (2*a*y-z)
    let f : QuadData → ℝ := fun q' => (q'.2.1+s*Real.sqrt (delta q'))/(2*q'.1)
    have hcN : Continuous (fun q' : QuadData => q'.2.1+s*Real.sqrt (delta q')) := by
      unfold delta
      fun_prop
    have hcD : Continuous (fun q' : QuadData => 2*q'.1) := by fun_prop
    have hc : ContinuousAt f (a,z,p) :=
      hcN.continuousAt.div hcD.continuousAt (mul_ne_zero (by norm_num) ha)
    have hbase : f (a,z,p)=y := by
      dsimp [f]
      rw [hd,Real.sqrt_sq_eq_abs]
      change (z+sqSign (2*a*y-z)*|2*a*y-z|)/(2*a)=y
      rw [sqSign_abs]
      field_simp
      ring
    have evpos : ∀ᶠ q' in 𝓝 (a,z,p), f q' ∈ Ioi 0 :=
      hc (by rw [hbase]; exact Ioi_mem_nhds hy)
    have evne : ∀ᶠ q' : QuadData in 𝓝 (a,z,p), q'.1 ≠ 0 :=
      continuous_fst.continuousAt (isOpen_ne.mem_nhds ha)
    refine ⟨f,hc,hbase,?_⟩
    filter_upwards [evpos,evne] with q' hp' ha'
    refine ⟨hcN.continuousAt.div hcD.continuousAt (mul_ne_zero (by norm_num) ha'),hp',fun hδ => ?_⟩
    have hr := Real.sq_sqrt hδ
    have hs2 : (s*Real.sqrt (delta q'))^2=delta q' := by
      rw [mul_pow,show s^2=1 from sqSign_sq _,one_mul,hr]
    have hh : (q'.2.1+s*Real.sqrt (delta q'))*
      (q'.2.1+s*Real.sqrt (delta q')-q'.2.1*2) = 2*q'.1*q'.2.2 := by
      calc
        _ = (s*Real.sqrt (delta q'))^2-q'.2.1^2 := by ring
        _ = _ := by rw [hs2]; unfold delta; ring
    change q'.1*((q'.2.1+s*Real.sqrt (delta q'))/(2*q'.1))^2 -
      q'.2.1*((q'.2.1+s*Real.sqrt (delta q'))/(2*q'.1)) - q'.2.2/2 = 0
    field_simp
    rw [hh]
    ring
  · have ha0 := not_ne_iff.mp ha
    have hp := hn.resolve_left ha
    have hz : z≠0 := by intro hz; rw [ha0,hz] at hq; norm_num at hq; contradiction
    let s := sqSign z
    let den : QuadData → ℝ := fun q' => q'.2.1+s*Real.sqrt (delta q')
    let f : QuadData → ℝ := fun q' => -q'.2.2/den q'
    have hden : den (a,z,p)=2*z := by
      dsimp [den,s,delta]
      rw [ha0]; simp only [mul_zero,zero_mul,add_zero,Real.sqrt_sq_eq_abs]
      rw [sqSign_abs]
      ring
    have hdne : den (a,z,p)≠0 := by simp [hden,hz]
    have hdc : Continuous den := by unfold den delta; fun_prop
    have hc : ContinuousAt f (a,z,p) := by
      unfold f
      exact (by fun_prop : ContinuousAt (fun q' : QuadData => -q'.2.2) (a,z,p)).div hdc.continuousAt hdne
    have hbase : f (a,z,p)=y := by
      dsimp [f]
      rw [hden]
      field_simp
      rw [ha0] at hq
      linarith
    have evpos : ∀ᶠ q' in 𝓝 (a,z,p), f q' ∈ Ioi 0 :=
      hc (by rw [hbase]; exact Ioi_mem_nhds hy)
    have evne : ∀ᶠ q' in 𝓝 (a,z,p), den q' ≠ 0 :=
      hdc.continuousAt (isOpen_ne.mem_nhds hdne)
    refine ⟨f,hc,hbase,?_⟩
    filter_upwards [evpos,evne] with q' hp' hd'
    refine ⟨(by fun_prop : ContinuousAt (fun q' : QuadData => -q'.2.2) q').div hdc.continuousAt hd',hp',fun hδ => ?_⟩
    have hr := Real.sq_sqrt hδ
    have hs := sqSign_sq z
    have hs2 : (s*Real.sqrt (delta q'))^2=delta q' := by
      rw [mul_pow,show s^2=1 from hs,one_mul,hr]
    have hh : den q'^2 - 2*q'.2.1*den q' = 2*q'.1*q'.2.2 := by
      calc
        _ = (s*Real.sqrt (delta q'))^2-q'.2.1^2 := by unfold den; ring
        _ = _ := by rw [hs2]; unfold delta; ring
    dsimp [Qeq,f]
    field_simp
    linear_combination -(q'.2.2)*hh


theorem quadratic_local_root_open (q : QuadData) (y : ℝ) (hy : 0<y)
    (hq : Qeq q y) (hn : q.1≠0 ∨ q.2.2≠0) :
    ∃ (f : QuadData → ℝ) (U : Set QuadData), IsOpen U ∧ q∈U ∧
      ContinuousOn f U ∧ f q=y ∧ (∀ q'∈U, 0<f q' ∧ (0≤delta q' → Qeq q' (f q'))) := by
  obtain ⟨f,_,hb,he⟩ := quadratic_local_root_near q y hy hq hn
  obtain ⟨U,hsub,hU,hqU⟩ := mem_nhds_iff.mp he
  refine ⟨f,U,hU,hqU,fun p hp => (hsub hp).1.continuousWithinAt,hb,fun p hp => (hsub hp).2⟩

#print axioms quadratic_local_root_open
end
end MF01.FourBoundary
