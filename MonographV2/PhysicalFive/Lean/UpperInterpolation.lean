import UpperIdentity
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
theorem upper_solution_guards {y : ℝ} (H : y∈Ioo lo hi) :
 0 < solalpha y ∧ sollambda y < 0 ∧ 0 < solell y ∧ 0 < 1+(77/9)*sollambda y := by
 rcases H with ⟨hl,hu⟩;unfold lo at hl;unfold hi at hu
 have e1 : (130163/100000:ℝ)^2 < y^2 := by
   nlinarith [mul_pos (show 0 < -130163/100000-y by linarith) (show 0 < 130163/100000-y by linarith)]
 have e2 : y^2 < (130164/100000:ℝ)^2 := by
   nlinarith [mul_pos (show 0 < 130164/100000+y by linarith) (show 0 < 130164/100000-y by linarith)]
 refine ⟨?_,?_,?_,?_⟩ <;> dsimp [solalpha,sollambda,solell] <;> linarith only [hl,hu,e1,e2]

private def remFun (y v : ℝ) :=
 residual y v * solsecantQuot y v / upperWhole v (y-tangentSlope y*v)
private theorem straight_eq {y v : ℝ} (hp : Phi y=0) (den : upperWhole v (y-tangentSlope y*v) ≠0) :
 upperStraight (solalpha y) (sollambda y) (solell y) y v =
 solH0 y+v*solH1 y+v^2*remFun y v := by
 have dh : upperDen v (y-tangentSlope y*v) ≠0 := by
   intro h;apply den;simp [upperWhole,h]
 have dD : 1-4*v*(-1-(y-tangentSlope y*v))≠0 := by
   intro h;apply den;simp [upperWhole,h]
 have h := upper_exact_identity y v
 rw [hp,zero_mul,add_zero,←upper_cleared _ _ _ _ _ dh dD] at h
 unfold remFun upperStraight
 field_simp [den]
 linear_combination h

theorem upper_marked_values {y v z : ℝ} (hy : y∈Ioo lo hi) (hp : Phi y=0)
 (he : v=0 ∨ finiteTest y v⁻¹=0)
 (hz : reciprocalRows v (y-tangentSlope y*v) z=(0,0)) :
 upperConstant (solalpha y) (sollambda y) (solell y) v (y-tangentSlope y*v) z = solH0 y+v*solH1 y := by
 have hz' := upperArm_unique (upperDen_guard hy he) (congrArg Prod.snd hz)
 rw [hz']
 change upperStraight _ _ _ _ _=_
 rw [straight_eq hp (upper_whole_guard hy he)]
 have e0 : v^2*residual y v=0 := by
   rcases he with hv | hv
   · simp [hv]
   · rw [←(reciprocal_order_two hy).2 v,hv,mul_zero]
 unfold remFun
 grind

theorem upper_straight_jet {y : ℝ} (hp : Phi y=0) :
  HasDerivAt (upperStraight (solalpha y) (sollambda y) (solell y) y) (solH1 y) 0 := by
 let H := fun v : ℝ => upperWhole v (y-tangentSlope y*v)
 have hd : H 0≠0 := by norm_num [H,upperWhole,upperDen]
 have hc : Continuous H := by unfold H upperWhole upperDen;fun_prop
 have hrem : DifferentiableAt ℝ (remFun y) 0 := by
   have a : DifferentiableAt ℝ (fun v : ℝ => residual y v * solsecantQuot y v) 0 := by
      unfold residual solsecantQuot;fun_prop
   have b : DifferentiableAt ℝ H 0 := by unfold H upperWhole upperDen;fun_prop
   exact a.div b hd
 have q := ((hasDerivAt_id' (0:ℝ)).pow 2).mul hrem.hasDerivAt
 have d := ((hasDerivAt_const (0:ℝ) (solH0 y)).add ((hasDerivAt_id' 0).mul_const (solH1 y))).add q
 have ee : upperStraight (solalpha y) (sollambda y) (solell y) y =ᶠ[𝓝 0]
   (fun v : ℝ => solH0 y+v*solH1 y+v^2*remFun y v) := by
   filter_upwards [hc.continuousAt.eventually_ne hd] with v hv
   exact straight_eq hp hv
 simpa using d.congr_of_eventuallyEq ee

/-- Every solution germ of the two *original* lower equations has the same
zeroth- and first-order upper constant coefficient. The three simple marks
and the zero mark therefore agree in this last upper degree, simultaneously. -/
theorem all_constant_jets {y : ℝ} (hy : y∈Ioo lo hi) (hp : Phi y=0)
 {Y Z : ℝ → ℝ} (hY : Y 0=y) (dY : HasDerivAt Y (-tangentSlope y) 0)
 (g : ∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v)=(0,0)) :
 upperConstant (solalpha y) (sollambda y) (solell y) 0 (Y 0) (Z 0)=solH0 y ∧
 HasDerivAt (fun v => upperConstant (solalpha y) (sollambda y) (solell y) v (Y v) (Z v)) (solH1 y) 0 := by
 obtain ⟨h,d⟩ := upperConstant_true_jet hY dY g (solalpha y) (sollambda y) (solell y)
 rw [(upper_straight_jet hp).deriv] at d
 refine ⟨h.trans ?_,d⟩
 rw [straight_eq hp (upper_whole_guard hy (Or.inl rfl)),zero_mul,add_zero,zero_pow (by decide : 2≠0),zero_mul,add_zero]

#print axioms all_constant_jets
#print axioms upper_marked_values
#print axioms upper_solution_guards
end
end StructureCompetition.Physical45.CompensationRoots
