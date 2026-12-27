module

public import Ch6Upper.CubicLineCharts

/-! A common 55-coordinate certificate for signed monomial axes at degree 56.
The normalized polynomial map subtracts X³, so we subtract X³ from the
center of the target as well. All interval computations have denominator 2^224. -/
@[expose] public section
namespace AllAxes56
open Ch6Upper.Dyadic224 Ch6Upper.CubicLine Ch6Upper.Eight55 Polynomial
set_option exponentiation.threshold 512
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000

noncomputable def parameterRadius : ℝ := 1 / 2^68
noncomputable def readoutRadius : ℝ := 1 / 2^102

def weights : List Int := List.replicate 55 1
def invNum : Int := (2 : Int)^32 * U224
def stepNum : Int := (2 : Int)^316
def errNum : Int := (2 : Int)^446
def pointBalls (p : List Int) : List B224 := p.map bPoint
def boxBalls (p : List Int) : List B224 := p.map (fun c => ⟨c,(2:Int)^156⟩)
def column (p : List Int) (k : ℕ) :=
  evalC8JacCol (boxBalls p) (evalC8Ball (boxBalls p)) k
def targetBall (j : ℕ) (s : Int) (k : ℕ) : B224 :=
  bSub (bPoint ((if k = j then s else 0) * U224)) (pGet (pPower 3) k)
def centerStep (j : ℕ) (s : Int) (p : List Int) : List B224 :=
  let z := (evalC8Ball (pointBalls p)).out
  (List.range 55).map fun k => bSub (pGet z k) (targetBall j s k)

noncomputable section
def mid (p : List Int) : VecN 55 := fun i => (listGetInt p i.val : ℝ) / U224R
def targetVec (j : ℕ) (s : Int) : VecN 55 :=
  fun i => (if i.val = j then (s:ℝ) else 0) - ((X:ℝ[X])^3).coeff i.val

def AxisBox (j : ℕ) (s : Int) : Prop :=
  ∀ t : VecN 55, (∀ i, |t i - (if i.val = j then (s:ℝ) else 0)| ≤ readoutRadius) →
    ∃ q : ℝ[X], MultiplicationBudget.Computes (MultiplicationBudget.inputs ℝ) 8 q ∧
      q.natDegree ≤ 56 ∧ q.coeff 56 = 1 ∧ q.coeff 55 = 0 ∧ ∀ i : Fin 55, q.coeff i.val = t i

theorem target_mem (j : ℕ) (s : Int) (i : Fin 55) :
    (targetBall j s i.val).Mem (targetVec j s i) := by
  apply bSub_mem _ (polyMem_power 3 i.val)
  have h := bPoint_mem ((if i.val = j then s else 0) * U224)
  rw [Int.cast_mul, U224_cast, mul_div_cancel_right₀ _ U224R_pos.ne'] at h
  by_cases e : i.val = j
  · simpa only [ite_eq_left e] using h
  · simpa only [ite_eq_right e, Int.cast_zero] using h

theorem mapped (f : Int → B224) :
    ∀ (p : List Int) (i : ℕ), i < p.length →
      (p.map f).getD i bZero = f (listGetInt p i)
  | [], _, h => by simp at h
  | _::_, 0, _ => rfl
  | _::xs, i+1, h => mapped f xs i (Nat.lt_of_succ_lt_succ h)

theorem unit (i : Fin 55) : ((listGetInt weights i.val : ℝ) / 1) = 1 := by
  have h : listGetInt weights i.val = 1 := by fin_cases i <;> decide
  rw [h]
  norm_num

theorem certified (j : ℕ) (s : Int) (p : List Int) (raw : List (List Int))
    (errors : List B224) (vectors : List (List B224))
    (hlen : p.length = 55) (hκ : (2:Int)^156 < listGetInt p 23)
    (hstep : centerStep j s p = errors)
    (hcols : ∀ k : Fin 55, column p k.val = listGetRowB224 vectors k.val)
    (hc : checkWeightedCert224 55 raw errors vectors weights
      invNum 1 stepNum 1 errNum 1 = true) : AxisBox j s := by
  have center (i : Fin 55) :
      (pGet errors i.val).Mem (cubic8Map (mid p) i - targetVec j s i) := by
    have hz : ∀ k : Fin 55, ((pointBalls p).getD k.val bZero).Mem (mid p k) := by
      intro k
      rw [pointBalls, mapped _ _ _ (by rw [hlen]; exact k.isLt)]
      exact bPoint_mem _
    rw [← hstep, centerStep, pGet_map_range _ _ _ i.isLt]
    exact bSub_mem ((evalC8Ball_sound hz).out i.val) (target_mem j s i)
  have jacobian (z : VecN 55)
      (hz : ∀ i, |z i - mid p i| ≤ parameterRadius * ((listGetInt weights i.val : ℝ) / 1))
      (k l : Fin 55) : (pGet (listGetRowB224 vectors k.val) l.val).Mem
        (fderiv ℝ cubic8Map z (Pi.single k 1) l) := by
    have hb : ∀ i : Fin 55, ((boxBalls p).getD i.val bZero).Mem (z i) := by
      intro i
      rw [boxBalls, mapped _ _ _ (by rw [hlen]; exact i.isLt)]
      change |z i - mid p i| ≤ (((2:Int)^156 : Int) : ℝ) / U224R
      rw [show (((2:Int)^156 : Int) : ℝ) / U224R = parameterRadius by
        norm_num [U224R, parameterRadius]]
      simpa only [unit,mul_one] using hz i
    rw [← hcols k]
    exact evalC8JacCol_sound hb (evalC8Ball_sound hb) k l
  have he : (errNum : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) = 1/4 := by
    norm_num [errNum,U224R]
  have hm : (invNum : ℝ) / (((1 : Int) : ℝ)*U224R) * 1 = 2^32 := by
    norm_num [invNum,U224,U224R]
  obtain ⟨δ,ψ,hδ,hψ⟩ := analytic_inverse_of_checkWeightedCert224
    cubic8Map (mid p) (targetVec j s) raw errors vectors weights 1 parameterRadius readoutRadius
    invNum 1 stepNum 1 errNum 1 hc one_pos
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [parameterRadius]) (by norm_num [readoutRadius]) (by rw [he]; norm_num)
    (by rw [he,hm]; norm_num [stepNum,U224R,parameterRadius,readoutRadius])
    (fun z _ => cubic8Map_analyticAt z) center jacobian
  intro t ht
  let y : VecN 55 := fun i => t i - ((X:ℝ[X])^3).coeff i.val
  obtain ⟨hs,hmap,_⟩ := hψ y (fun i => by
    unfold y targetVec
    rw [sub_sub_sub_cancel_right]
    exact lt_of_le_of_lt (ht i) hδ)
  have hpos : parameterRadius < mid p 23 := by
    rw [show parameterRadius = (2:ℝ)^156 / U224R by norm_num [U224R, parameterRadius]]
    change (2:ℝ)^156 / U224R < (listGetInt p 23 : ℝ) / U224R
    exact div_lt_div_of_pos_right (by exact_mod_cast hκ) U224R_pos
  have hk : 0 < ψ y 23 := by
    have e : |ψ y 23 - mid p 23| ≤ parameterRadius := by
      simpa only [unit,mul_one] using (hs 23).le
    linarith only [(abs_sub_le_iff.mp e).2, hpos]
  obtain ⟨hd,h56,h55⟩ := cubic8Poly_centered (ψ y)
  refine ⟨_,cubic8Poly_computes _ hk,hd,h56,h55,fun i => ?_⟩
  have h := congrFun hmap i
  unfold cubic8Map y at h
  rw [coeff_sub] at h
  linarith only [h]

#print axioms target_mem
#print axioms certified
end
end AllAxes56
