module
public import Ch6Upper.Plane56AxisBase

@[expose] public section

/-! The second axis in ordinary coefficients. The chart used here subtracts
X³. We subtract it also from the translated target, before rounding. -/
namespace Ch6Upper.Plane56.Axis
open Ch6Upper.Dyadic224 Ch6Upper.CubicLine Ch6Upper.Eight55 Polynomial
noncomputable section
set_option exponentiation.threshold 512
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

def reference : ℝ[X] :=
  (X+C (-3/112:ℝ))^56 + C (3/2:ℝ) * (X+C (-3/112:ℝ))^55
def targetVec : VecN 55 := fun i => (reference - X^3).coeff i.val

theorem translated_axis :
    reference = (X - C (3/112 : ℝ))^55 * (X + C (165/112 : ℝ)) := by
  have e : (X : ℝ[X]) + C (-3/112:ℝ) = X - C (3/112:ℝ) := by
    rw [neg_div,map_neg,sub_eq_add_neg]
  have h : (X : ℝ[X]) + C (-3/112:ℝ) + C (3/2:ℝ) = X + C (165/112:ℝ) := by
    rw [add_assoc,←map_add]
    norm_num
  unfold reference
  rw [pow_succ,mul_comm (C (3/2:ℝ)),←mul_add,h,e]

private theorem clear_power {j n : ℕ} (hj : j ≤ n) :
    (-3/112:ℝ)^(n-j)*(n.choose j:ℝ)*112^n =
      (n.choose j:ℝ)*(-3)^(n-j)*112^j := by
  have e : (112:ℝ)^n = 112^(n-j)*112^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  rw [e,div_pow]
  field_simp

theorem target_ratio (i : Fin 55) :
    targetVec i = (numerator i.val:ℝ) / (denominator:ℝ) := by
  have hd : (denominator:ℝ) ≠ 0 := by norm_num [denominator]
  rw [eq_div_iff hd]
  have a := clear_power (j:=i.val) (n:=56) (by omega)
  have b := clear_power (j:=i.val) (n:=55) (by omega)
  unfold targetVec reference
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_X_add_C_pow,coeff_X_add_C_pow,coeff_X_pow]
  unfold numerator denominator
  by_cases h : i.val = 3
  · rw [ite_eq_left h,ite_eq_left h]
    push_cast
    linear_combination 2*a+336*b
  · rw [ite_eq_right h,ite_eq_right h]
    push_cast
    linear_combination 2*a+336*b

theorem roundRatio_mem (n d : Int) (hd : 0 < d) :
    (roundRatio n d).Mem ((n:ℝ) / d) := by
  let q := n*U224/d
  let r := n*U224%d
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hr : (0:ℝ) ≤ r := by
    exact_mod_cast (show (0:Int) ≤ r from Int.emod_nonneg _ hd.ne')
  have hl : (r:ℝ) < d := by
    exact_mod_cast (show r < d from Int.emod_lt_of_pos _ hd)
  have he : (n:ℝ)*U224R = (r:ℝ)+(d:ℝ)*(q:ℝ) := by
    rw [← U224_cast]
    exact_mod_cast (Int.emod_add_mul_ediv (n*U224) d).symm
  have hu := U224R_pos
  have eq : (n:ℝ) / d - (q:ℝ) / U224R = (r:ℝ) / d / U224R := by
    field_simp
    linarith only [he]
  change |(n:ℝ) / d - (q:ℝ) / U224R| ≤ ((1:Int):ℝ)/U224R
  rw [eq,Int.cast_one,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((div_le_one hdp).mpr hl.le) hu.le

theorem target_mem (i : Fin 55) : (targetBall i.val).Mem (targetVec i) := by
  rw [target_ratio]
  exact roundRatio_mem _ _ (by decide)

def mid : VecN 55 := fun i => (listGetInt point i.val : ℝ) / U224R

theorem mapped (f : Int → B224) :
    ∀ (p : List Int) (i : ℕ), i < p.length →
      (p.map f).getD i bZero = f (listGetInt p i)
  | [], _, h => by simp at h
  | _::_, 0, _ => rfl
  | _::xs, i+1, h => mapped f xs i (Nat.lt_of_succ_lt_succ h)

theorem original_step (i : Fin 55) :
    (pGet errors i.val).Mem (cubic8Map mid i - targetVec i) := by
  have hz : ∀ j : Fin 55, (pointBalls.getD j.val bZero).Mem (mid j) := by
    intro j
    rw [pointBalls,mapped _ _ _ (by rw [show point.length = 55 by decide]; exact j.isLt)]
    exact bPoint_mem _
  rw [←step_eval,centerStep,pGet_map_range _ _ _ i.isLt]
  exact bSub_mem ((evalC8Ball_sound hz).out i.val) (target_mem i)

#print axioms translated_axis
#print axioms target_ratio
#print axioms roundRatio_mem
#print axioms original_step
end
end Ch6Upper.Plane56.Axis
