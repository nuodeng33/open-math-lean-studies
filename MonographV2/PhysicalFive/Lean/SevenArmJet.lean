import SevenArmLower

/-! The tangent line is only a first-order approximation. Its two reciprocal
residuals have zero derivative at the repeated mark. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Filter Topology
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2150000
attribute [local fun_prop] analyticAt_fst analyticAt_snd

def rowAlong (p : ℝ × ℝ) := reciprocalRows p.1 p.2 (upperArm p.1 p.2)
def rowError (y v : ℝ) := reciprocalRows v (lineY y v) (lineZ y v)

theorem row_diff (y : ℝ) : DifferentiableAt ℝ rowAlong (0,y) := by
  have hd : upperDen 0 y ≠ 0 := by norm_num [upperDen]
  have hx : AnalyticAt ℝ (fun p : ℝ × ℝ => upperOff p.1 p.2) (0,y) := by unfold upperOff; fun_prop
  have hz : AnalyticAt ℝ (fun p : ℝ × ℝ => upperDen p.1 p.2) (0,y) := by unfold upperDen; fun_prop
  have ha : AnalyticAt ℝ (fun p : ℝ × ℝ => upperArm p.1 p.2) (0,y) := hx.neg.div hz hd
  apply AnalyticAt.differentiableAt
  change AnalyticAt ℝ (fun p : ℝ × ℝ => reciprocalRows p.1 p.2 (upperArm p.1 p.2)) (0,y)
  simp only [reciprocal_explicit,explicitRows]
  apply AnalyticAt.prod <;> fun_prop

theorem row_jet {y : ℝ} (hp : Phi y = 0) :
    HasDerivAt (rowError y) 0 0 := by
  obtain ⟨Y,Z,hY,_,_,_,dY,hrows,_⟩ := true_lower_germ hp
  have hd : ContinuousAt (fun v : ℝ => upperDen v (Y v)) 0 := by
    have h := dY.continuousAt
    unfold upperDen
    fun_prop
  have hn := hd.eventually_ne (show upperDen 0 (Y 0) ≠ 0 by norm_num [upperDen])
  have he : (rowAlong ∘ (fun v => (v,Y v))) =ᶠ[𝓝 (0:ℝ)] fun _ => (0 : ℝ × ℝ) := by
    filter_upwards [hrows,hn] with v eri en
    have h := upperArm_unique en (congrArg Prod.snd eri)
    rw [Function.comp_apply,rowAlong]
    change reciprocalRows v (Y v) (upperArm v (Y v)) = _
    rw [← h]
    exact eri
  have s : HasDerivAt (lineY y) (-tangentSlope y) 0 := by
    have h := (hasDerivAt_const 0 y).sub ((hasDerivAt_id' 0).const_mul (tangentSlope y))
    rw [mul_one,zero_sub] at h
    exact h
  have a := (row_diff y).hasFDerivAt
  have ha := a.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' 0).prodMk dY)
    (Prod.ext rfl hY.symm)
  have hb := a.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' 0).prodMk s)
    (Prod.ext rfl (show y = lineY y 0 by simp [lineY]))
  have eq := ha.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  rw [eq] at hb
  exact hb

theorem correction_jet {y : ℝ} (hp : Phi y = 0) (k n : ℝ) (i : ℕ) :
    HasDerivAt (fun v => correction k n i (rowError y v)) 0 0 := by
  have hd : DifferentiableAt ℝ (correction k n i) (rowError y 0) := by
    unfold correction
    split
    · fun_prop
    split <;> fun_prop
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 (row_jet hp)
  rw [map_zero] at h
  exact h

#print axioms row_jet
#print axioms correction_jet
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
