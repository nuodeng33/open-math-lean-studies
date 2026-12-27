import TangentVelocity
import StructureCompetition.Transition45.Implicit
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Filter Topology
attribute [local fun_prop] analyticAt_fst analyticAt_snd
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


private def L (Y z : ℝ) : ℝ := -22*Y^2*z/3 - 409509694*Y*z/68474599 + 233850595*Y/68474599 - 11*z^2/12 - 214408183*z/205423797 + 6945520109/821695188
private def Q (Y z : ℝ) : ℝ := -11*Y*z^2/3 - 11*z^2/3 + 233850595*z/68474599

private def den (p : ℝ × ℝ) : ℝ := 2763673*p.2*p.1+491896022*p.1^2-425396426*p.1-136949198
private def off (p : ℝ × ℝ) : ℝ := 2763673*p.2^2+491896022*p.2*p.1-466196548*p.2+730216683*p.1-670336542
private def arm (p : ℝ × ℝ) : ℝ := -off p/den p
private def F (p : ℝ × ℝ) : ℝ := (-11/205423797)*Phi p.2+
  p.1*(L p.2 (arm p)+p.1*Q p.2 (arm p))
private theorem first_eq (v y z : ℝ) :
 (reciprocalRows v y z).1 = (-11/205423797)*Phi y + v*(L y z+v*Q y z) := by
 change (copyRows v y z).1 = _
 dsimp [copyRows,L,Q,Phi];ring
private theorem second_eq (v y z : ℝ) :
 (reciprocalRows v y z).2 = (-11/183184128)*(den (v,y)*z+off (v,y)) := by
 change (copyRows v y z).2 = _
 dsimp [copyRows,den,off];ring
private theorem den_center (y : ℝ) : den (0,y) ≠ 0 := by norm_num [den]
private theorem arm_an (y : ℝ) : AnalyticAt ℝ arm (0,y) := by
  have ha : AnalyticAt ℝ off (0,y) := by unfold off;fun_prop
  have hd : AnalyticAt ℝ den (0,y) := by unfold den;fun_prop
  exact ha.neg.div hd (den_center y)
private theorem F_an (y : ℝ) : AnalyticAt ℝ F (0,y) := by
  have hz := arm_an y
  unfold F Phi L Q
  fun_prop
private theorem reg (y : ℝ) : Transition45.Regular F (0,y) := by
  have ha := (F_an y).hasStrictFDerivAt.hasFDerivAt
  have partialD := ha.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) y)
  let p := (-11/205423797)*(phiPrime y)
  have hg : F ∘ (fun b : ℝ => ((0:ℝ),b)) = (fun b => (-11/205423797)*Phi b) := by
    funext b;simp [F]
  rw [hg] at partialD
  have hi := hasDerivAt_id' y
  have hphi := (((((hi.pow 3).const_mul 68474599).add ((hi.pow 2).const_mul 43209863)).add (hi.const_mul 58644168)).add_const 154132926)
  have hp : HasDerivAt Phi (phiPrime y) y := by
    convert hphi using 1
    · rfl
    · dsimp [phiPrime];ring
  have hx := (hp.const_mul (-11/205423797)).hasFDerivAt
  have hne : p ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt (phiPrime_pos y))
  unfold Transition45.Regular
  rw [partialD.unique hx]
  refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ p hne).toContinuousLinearEquiv,?_⟩
  apply ContinuousLinearMap.ext
  intro z
  change p*z=z*p
  exact mul_comm _ _
/-- There is an actual locally unique analytic germ at the reciprocal double
mark, solving both original lower equations; its Y speed is the certified one. -/
theorem true_lower_germ {y : ℝ} (hp : Phi y=0) :
 ∃ Y Z : ℝ → ℝ, Y 0=y ∧ Z 0=zeroArm y ∧ AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
 HasDerivAt Y (-tangentSlope y) 0 ∧
 (∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v)=(0,0)) ∧
 (∀ᶠ p in 𝓝 ((0:ℝ),y), ∀ z, reciprocalRows p.1 p.2 z=(0,0) → Y p.1=p.2 ∧ Z p.1=z) := by
  have hF : F (0,y) = 0 := by simp [F,hp]
  obtain ⟨Y,ay,hb⟩ := Transition45.analytic_branch (F_an y) (reg y) hF
  let Z := fun v : ℝ => arm (v,Y v)
  have aZ : AnalyticAt ℝ Z 0 := by
    have aa : AnalyticAt ℝ (fun v : ℝ => (v,Y v)) 0 := analyticAt_id.prod ay
    apply AnalyticAt.comp (g:=arm) _ aa
    simpa [hb.start] using arm_an y
  have den_an : Continuous den := by unfold den;fun_prop
  have dn := den_an.continuousAt.eventually_ne (den_center y)
  have H : ∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v) = (0,0) := by
    filter_upwards [hb.solves,hb.graph.eventually dn] with v hv hn
    apply Prod.ext
    · exact (first_eq _ _ _).trans hv
    · rw [second_eq]
      dsimp [Z,arm];field_simp [hn];ring
  have h0 := (reciprocal_contact _ _).mp H.self_of_nhds
  have hd := ay.differentiableAt.hasDerivAt
  have vel := true_contact_velocity hd aZ.differentiableAt H
  rw [hb.start] at vel h0
  refine ⟨Y,Z,hb.start,h0.2,ay,aZ,vel ▸ hd,H,?_⟩
  filter_upwards [hb.unique,dn] with p hu hn
  intro z hz
  have hq := congrArg Prod.snd hz
  rw [second_eq] at hq
  have he : den p*z+off p =0 := (mul_eq_zero.mp hq).resolve_left (by norm_num)
  have hz' : z = arm p := by unfold arm;apply (eq_div_iff hn).mpr;linarith [he,mul_comm z (den p)]
  have hf : F p=0 := by
    have hs := congrArg Prod.fst hz
    rw [first_eq,hz'] at hs
    exact hs
  have hh := hu hf
  exact ⟨hh,by dsimp [Z];rw [hh];exact hz'.symm⟩
#print axioms true_lower_germ
end
end StructureCompetition.Physical45.CompensationRoots

