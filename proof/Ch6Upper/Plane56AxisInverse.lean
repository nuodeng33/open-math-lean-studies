module
public import Ch6Upper.Plane56AxisReference
public import Ch6Upper.Plane56AxisCertificate

@[expose] public section

/-! Solve a whole coefficient box about the translated second axis. The
normalization subtracts X³ on *both* sides of the chart equation. -/
namespace Ch6Upper.Plane56.Axis
open Ch6Upper.Dyadic224 Ch6Upper.CubicLine Ch6Upper.Eight55 Polynomial
noncomputable section
set_option exponentiation.threshold 512
set_option maxRecDepth 24000
set_option maxHeartbeats 4400000

def parameterRadius : ℝ := 1 / 2^68
def readoutRadius : ℝ := 1 / 2^92

theorem unit (i : Fin 55) : ((listGetInt weights i.val : ℝ) / 1) = 1 := by
  have h : listGetInt weights i.val = 1 := by fin_cases i <;> decide
  rw [h]
  norm_num

theorem on_box {z : VecN 55} (hz : ∀ i, |z i - mid i| ≤ parameterRadius) :
    ∀ j : Fin 55, (boxBalls.getD j.val bZero).Mem (z j) := by
  intro j
  rw [boxBalls,mapped _ _ _ (by rw [show point.length = 55 by decide]; exact j.isLt)]
  change |z j - mid j| ≤ (((2:Int)^156 : Int) : ℝ) / U224R
  rw [show (((2:Int)^156 : Int) : ℝ) / U224R = parameterRadius by
        norm_num [U224R,parameterRadius]]
  exact hz j

theorem jacobian (z : VecN 55)
    (hz : ∀ i, |z i - mid i| ≤ parameterRadius * ((listGetInt weights i.val : ℝ) / 1))
    (k p : Fin 55) : (pGet (listGetRowB224 vectors k.val) p.val).Mem
      (fderiv ℝ cubic8Map z (Pi.single k 1) p) := by
  have hb := on_box (z:=z) (fun j => by simpa only [unit,mul_one] using hz j)
  rw [←all_columns k]
  exact evalC8JacCol_sound hb (evalC8Ball_sound hb) k p

theorem kappa {z : VecN 55} (hz : ∀ i, |z i - mid i| ≤ parameterRadius) :
    (1:ℝ) / 10 < z 23 := by
  have h := (abs_sub_le_iff.mp (hz 23)).2
  have hg : U224R < 10 * ((listGetInt point 23 : ℝ) - 2^156) := by
    rw [← U224_cast]
    exact_mod_cast guard
  have hR : (2:ℝ)^156 / U224R = parameterRadius := by norm_num [U224R,parameterRadius]
  have h' : 1 / 10 < mid 23 - parameterRadius := by
    rw [← hR]
    change (1:ℝ) / 10 < (listGetInt point 23 : ℝ) / U224R - 2^156 / U224R
    rw [←sub_div,lt_div_iff₀ U224R_pos]
    linarith only [hg]
  linarith only [h,h']

theorem inverse :
    ∃ ψ : VecN 55 → VecN 55, ∀ y : VecN 55, (∀ i, |y i - targetVec i| ≤ readoutRadius) →
      cubic8Map (ψ y) = y ∧ AnalyticAt ℝ ψ y ∧
      Function.Bijective (fderiv ℝ cubic8Map (ψ y)) ∧
      1 / 10 < ψ y 23 ∧
      MultiplicationBudget.Computes (MultiplicationBudget.inputs ℝ) 8 (cubic8Poly (ψ y)) := by
  have he : (errNum : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) = 1/16 := by
    norm_num [errNum,U224R]
  have hm : (invNum : ℝ) / (((1 : Int) : ℝ)*U224R) * 1 = 512 := by
    norm_num [invNum,U224,U224R]
  obtain ⟨δ,ψ,hδ,hψ⟩ := analytic_inverse_of_checkWeightedCert224
    cubic8Map mid targetVec rawInverse errors vectors weights 1 parameterRadius readoutRadius
    invNum 1 stepNum 1 errNum 1 verified one_pos
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [parameterRadius]) (by norm_num [readoutRadius]) (by rw [he]; norm_num)
    (by rw [he,hm]; norm_num [stepNum,U224R,parameterRadius,readoutRadius])
    (fun z _ => cubic8Map_analyticAt z) original_step jacobian
  refine ⟨ψ,fun y hy => ?_⟩
  obtain ⟨hs,hmap,_,hbij,han⟩ := hψ y (fun j => lt_of_le_of_lt (hy j) hδ)
  have hk := kappa (z:=ψ y) (fun j => by simpa only [unit,mul_one] using (hs j).le)
  exact ⟨hmap,han,hbij,hk,cubic8Poly_computes _ (lt_trans (by norm_num) hk)⟩

theorem centered_readout (t : VecN 55)
    (ht : ∀ i, |t i - reference.coeff i.val| ≤ readoutRadius) :
    ∃ q : ℝ[X], MultiplicationBudget.Computes (MultiplicationBudget.inputs ℝ) 8 q ∧
      q.natDegree ≤ 56 ∧ q.coeff 56 = 1 ∧ q.coeff 55 = 0 ∧ ∀ i : Fin 55, q.coeff i.val = t i := by
  let y : VecN 55 := fun i => t i - ((X:ℝ[X])^3).coeff i.val
  obtain ⟨ψ,hψ⟩ := inverse
  obtain ⟨hm,_,_,_,hc⟩ := hψ y (fun i => by
    unfold y targetVec
    rw [coeff_sub,sub_sub_sub_cancel_right]
    exact ht i)
  obtain ⟨hd,h56,h55⟩ := cubic8Poly_centered (ψ y)
  refine ⟨_,hc,hd,h56,h55,fun i => ?_⟩
  have h := congrFun hm i
  unfold cubic8Map y at h
  rw [coeff_sub] at h
  linarith only [h]

#print axioms on_box
#print axioms jacobian
#print axioms kappa
#print axioms inverse
#print axioms centered_readout
end
end Ch6Upper.Plane56.Axis
