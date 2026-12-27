import SevenLowerActual

/-! Recover all thirteen arm entries on the compensation line, including
the two low readouts and the contact value of the derivative. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 BoxCheck.Four Set
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

def solveK (v x a b : ℝ) : ℝ := (a-2*v*b)/(1-4*v*x)
def solveE (v x a b : ℝ) : ℝ := (2*b-4*x*a)/(1-4*v*x)

theorem linear_arm (v x a b : ℝ) (hd : 1-4*v*x ≠ 0) :
    solveK v x a b + v*solveE v x a b = a ∧
      2*x*solveK v x a b + solveE v x a b/2 = b := by
  unfold solveK solveE
  simp only [div_eq_mul_inv]
  constructor
  · linear_combination a * mul_inv_cancel₀ hd
  linear_combination b * mul_inv_cancel₀ hd

def armCore (k n v Y z : ℝ) : Thirteen :=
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
  let K1 := solveK v x c0 c1
  let E1 := solveE v x c0 c1
  let K2 := solveK v x d0 d1
  let E2 := solveE v x d0 d1
  let c := (-769/86)+v*((29/12)-(-769/86))
  let d := (-428696081/10176896)+v*((79602215/4260096)-(-428696081/10176896))
  ![x,Y+v*z,1-z,k*K1,k*E1,n*K1+k^2*K2,n*E1+k^2*E2,
    ph3,ph2,-1+4*v,-1+5*v,k*c,n*c+k^2*(d-x*K1^2-K1*E1/2-v*E1^2/4)]

def mark (y v : ℝ) : Thirteen :=
  armCore (cubeScale y) (secondScale y) v (lineY y v) (lineZ y v)

def markSlope (y v V : ℝ) : Thirteen :=
  if v = V then deriv (mark y) v else (V-v)⁻¹ • (mark y V-mark y v)

def chart (y v V : ℝ) : Marks45.Chart :=
  markedChart y (v,V) (frame y) (mark y v - v • markSlope y v V) (markSlope y v V)

theorem all_guards {y : ℝ} (h : y ∈ Ioo lo hi) (v V : ℝ) :
    (∀ t, armGuard (chart y v V) t) ∧ pivot (chart y v V).1 ≠ 0 ∧
    (Strict (chart y v V) ↔ v ≠ V) := by
  have hg (t) : armGuard (chart y v V) t := markChart_guard h _ _ _ _ t
  have hp : pivot (chart y v V).1 ≠ 0 := (pivot_positive h).ne'
  have hd : discriminant (chart y v V) = (v-V)^2 := markChart_disc ..
  refine ⟨hg,hp,fun hs => ?_,fun hd' => ⟨?_,fun t _ => hg t,hp⟩⟩
  · simpa [hd,sq_pos_iff,sub_eq_zero] using hs.distinct
  rw [hd]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hd')

theorem mark_x (y v : ℝ) : mark y v 0 = -1-y+v*tangentSlope y := by
  change -1-(y-tangentSlope y*v) = _
  ring

theorem line_at (y v V t : ℝ) :
    interpolate (chart y v V) t 0 = -1-y+t*tangentSlope y := by
  simp [interpolate,chart,markedChart]

theorem mark_left (y v V : ℝ) : interpolate (chart y v V) v = mark y v := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [line_at,mark_x]
  simp only [interpolate,chart,markedChart,Pi.add_apply,Pi.smul_apply,
    Function.update_of_ne h,Pi.sub_apply,sub_add_cancel]

theorem mark_right (y v V : ℝ) : interpolate (chart y v V) V = mark y V := by
  by_cases h : v = V
  · subst V
    exact mark_left ..
  have e : (mark y v - v • markSlope y v V) + V • markSlope y v V = mark y V := by
    rw [sub_add_eq_add_sub,add_sub_assoc,← sub_smul,markSlope,ite_eq_right h,
      smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm h)),add_sub_cancel]
  funext i
  by_cases hi : i = 0
  · subst i
    rw [line_at,mark_x]
  simpa only [interpolate,chart,markedChart,Pi.add_apply,Pi.smul_apply,
    Function.update_of_ne hi] using congrFun e i

#print axioms linear_arm
#print axioms all_guards
#print axioms mark_left
#print axioms mark_right
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
