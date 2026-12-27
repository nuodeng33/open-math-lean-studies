import AnalyticGerm
import PositiveUpper
import Mathlib.Analysis.Calculus.Deriv.Inv
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set Filter Topology
def upperDen (v Y : ℝ) := 2763673*Y*v+491896022*v^2-425396426*v-136949198
def upperOff (v Y : ℝ) := 2763673*Y^2+491896022*Y*v-466196548*Y+730216683*v-670336542
def upperArm (v Y : ℝ) := -upperOff v Y / upperDen v Y
def upperConstant (α lam e v Y z : ℝ) : ℝ :=
 let h : ℝ := -1/3
 let j : ℝ := -671/516
 let m : ℝ := -783751277/183184128
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let J := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*Y^2-2*z*Y*D+v*(1-z^2*D))/4
 let ph3 := 1-2*v-J
 let ph2 := -K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-J-h*ph3
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*j^2-j-x
 let cross (p q r s : ℝ) := (p*s+r*q-2*x*p*r-2*v*q*s)/D
 ph3*e+ph2*(1+7*lam/3)+α*cross c0 c1 d0 d1+lam*cross c0 c1 c0 c1

private def copyRows (v Y z : ℝ) : ℝ × ℝ :=
 let h : ℝ := -1/3
 let j : ℝ := -671/516
 let m : ℝ := -783751277/183184128
 let M := -1/3-2*m
 let x := -1-Y
 let D := 1-4*v*x
 let B := Y+v
 let J := (1+4*x*Y-z*D)/2
 let K := (2*Y+4*x*Y^2-2*z*Y*D+v*(1-z^2*D))/4
 let arm := Y+v*z
 let ph3 := ((1)+v*((-1)-(1)))-J
 let ph2 := ((0)+v*((0)-(0)))-K
 let c0 := ((155/258)+v*((407/258)-(155/258)))-h*B-j-2*x
 let c1 := ((-889/258)+v*((953/516)-(-889/258)))-j*B-J-h*ph3
 let c2 := ((2981/516)+v*((869/258)-(2981/516)))-j*ph3-ph2
 let d0 := ((814281965/91592064)+v*((762497903/91592064)-(814281965/91592064)))-m-h*(2*j*v+1)
 let d1 := ((-2195570761/91592064)+v*((51748235/20353792)-(-2195570761/91592064)))-B*m-h*c0-v*j^2-j-x
 let d2 := ((6596951591/183184128)+v*((387211765/91592064)-(6596951591/183184128)))-j*c0-c1-m*ph3
 let f := c2-(1-z)*c0/2-arm*c1
 let q := d2-(1-z)*d0/2-arm*d1
 (f+2*j/M*q,q)
theorem upper_row_linear (v Y z : ℝ) :
 (reciprocalRows v Y z).2=(-11/183184128)*(upperDen v Y*z+upperOff v Y) := by
 change (copyRows v Y z).2=(-11/183184128)*(upperDen v Y*z+upperOff v Y)
 dsimp [copyRows,upperDen,upperOff]
 ring

theorem upperDen_chart {y v : ℝ} (hv : v≠0) :
 (-11/183184128)*upperDen v (y-tangentSlope y*v)=v^2*q1 y v⁻¹ := by
 let Y := y-tangentSlope y*v
 have e0 := congrArg Prod.snd (reciprocal_finite y v 0 hv)
 have e1 := congrArg Prod.snd (reciprocal_finite y v 1 hv)
 change (reciprocalRows v Y 0).2=v*(lowerRows y v⁻¹ (Y+v*0)).2 at e0
 change (reciprocalRows v Y 1).2=v*(lowerRows y v⁻¹ (Y+v*1)).2 at e1
 have a0 := (lower_rows_taylor y v⁻¹ (Y+v*0-y)).2
 have a1 := (lower_rows_taylor y v⁻¹ (Y+v*1-y)).2
 rw [show y+(Y+v*0-y)=Y+v*0 by ring] at a0
 rw [show y+(Y+v*1-y)=Y+v*1 by ring] at a1
 rw [upper_row_linear,a0] at e0
 rw [upper_row_linear,a1] at e1
 change (-11/183184128)*upperDen v Y=_
 linear_combination e1-e0

theorem upperDen_guard {y v : ℝ} (hy : y∈Ioo lo hi)
 (he : v=0 ∨ finiteTest y v⁻¹=0) : upperDen v (y-tangentSlope y*v)≠0 := by
 by_cases hv : v=0
 · subst v;norm_num [upperDen]
 · have hp := (pivot_positive hy (he.resolve_left hv)).ne'
   intro ez
   have a:=upperDen_chart (y:=y) hv
   rw [ez,mul_zero] at a
   exact (mul_ne_zero (pow_ne_zero 2 hv) hp) a.symm

theorem upperArm_unique {v Y z : ℝ} (hd : upperDen v Y ≠0)
 (hq : (reciprocalRows v Y z).2=0) : z=upperArm v Y := by
 rw [upper_row_linear] at hq
 have h := (mul_eq_zero.mp hq).resolve_left (by norm_num)
 unfold upperArm
 apply (eq_div_iff hd).mpr
 linarith [mul_comm z (upperDen v Y)]

def upperAlong (α l e : ℝ) (p : ℝ × ℝ) := upperConstant α l e p.1 p.2 (upperArm p.1 p.2)
def upperStraight (α l e y : ℝ) (v : ℝ) := upperAlong α l e (v,y-tangentSlope y*v)
attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem upperAlong_diff (α l e y : ℝ) : DifferentiableAt ℝ (upperAlong α l e) (0,y) := by
 have hd : upperDen 0 y≠0 := by norm_num [upperDen]
 have hx : AnalyticAt ℝ (fun p : ℝ × ℝ => upperOff p.1 p.2) (0,y) := by unfold upperOff;fun_prop
 have hz : AnalyticAt ℝ (fun p : ℝ × ℝ => upperDen p.1 p.2) (0,y) := by unfold upperDen;fun_prop
 have ha : AnalyticAt ℝ (fun p : ℝ × ℝ => upperArm p.1 p.2) (0,y) := hx.neg.div hz hd
 apply AnalyticAt.differentiableAt
 change AnalyticAt ℝ (fun p : ℝ × ℝ => upperConstant α l e p.1 p.2 (upperArm p.1 p.2)) (0,y)
 simp (config := {zeta := true}) only [upperConstant]
 fun_prop (disch := norm_num)

/-- The straight-line surrogate computes *the true derivative* of the constant
upper row along every real analytic solution germ at this double mark. -/
theorem upperConstant_true_jet {Y Z : ℝ → ℝ} {y : ℝ} (hY : Y 0=y)
 (dY : HasDerivAt Y (-tangentSlope y) 0)
 (hrows : ∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v)=(0,0)) (α l e : ℝ) :
 upperConstant α l e 0 (Y 0) (Z 0)=upperStraight α l e y 0 ∧
 HasDerivAt (fun v => upperConstant α l e v (Y v) (Z v)) (deriv (upperStraight α l e y) 0) 0 := by
 have hd : ContinuousAt (fun v : ℝ => upperDen v (Y v)) 0 := by
   have h := dY.continuousAt
   unfold upperDen;fun_prop
 have hn := hd.eventually_ne (show upperDen 0 (Y 0)≠0 by norm_num [upperDen])
 have he : (fun v => upperConstant α l e v (Y v) (Z v)) =ᶠ[𝓝 (0:ℝ)]
            (fun v => upperAlong α l e (v,Y v)) := by
   filter_upwards [hrows,hn] with v eri en
   exact congrArg (upperConstant α l e v (Y v)) (upperArm_unique en (congrArg Prod.snd eri))
 have hr : HasFDerivAt (fun v : ℝ => (v,Y v)) _ 0 :=
    (hasDerivAt_id' 0).hasFDerivAt.prodMk dY.hasFDerivAt
 have s : HasDerivAt (fun v : ℝ => y-tangentSlope y*v) (-tangentSlope y) 0 := by
   convert (hasDerivAt_const 0 y).sub ((hasDerivAt_id' 0).const_mul (tangentSlope y)) using 1
   ring
 have hs := (hasDerivAt_id' (0:ℝ)).hasFDerivAt.prodMk s.hasFDerivAt
 have a := (upperAlong_diff α l e y).hasFDerivAt
 have a' : HasFDerivAt (upperAlong α l e) _ ((0:ℝ), Y 0) := hY.symm ▸ a
 have aa := (a'.comp 0 hr).hasDerivAt
 have ab := ((show HasFDerivAt (upperAlong α l e) _ ((0:ℝ),y-tangentSlope y*0) by simpa using a).comp 0 hs).hasDerivAt
 refine ⟨?_,?_⟩
 · simpa [upperStraight,hY] using he.self_of_nhds
 · change HasDerivAt _ (deriv ((upperAlong α l e) ∘ (fun v : ℝ => (v,y-tangentSlope y*v))) 0) 0
   rw [ab.deriv]
   simpa only [hY] using aa.congr_of_eventuallyEq he
#print axioms upperArm_unique
#print axioms upperDen_guard
#print axioms upperConstant_true_jet
end
end StructureCompetition.Physical45.CompensationRoots
