module

public import Ch6Upper.PublishedRowBounds
public import Ch6Upper.Seven42Universal

/-! The three uniform bounds on the original closed 43-coordinate box. -/
@[expose] public section
namespace Ch6Upper.Seven42
open Ch6Upper.Dyadic224
set_option maxRecDepth 200000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 512

private def boundN42 : Int := 277 * U224 - 1
private def boundE42 : Int := (2:Int) ^ 327 - 1
private def boundD42 : Int := (2:Int) ^ 416 - 1

private theorem row42_0 : checkWeightedRow224 0 (listGetRowInt Amat42 0)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_1 : checkWeightedRow224 1 (listGetRowInt Amat42 1)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_2 : checkWeightedRow224 2 (listGetRowInt Amat42 2)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_3 : checkWeightedRow224 3 (listGetRowInt Amat42 3)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_4 : checkWeightedRow224 4 (listGetRowInt Amat42 4)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_5 : checkWeightedRow224 5 (listGetRowInt Amat42 5)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_6 : checkWeightedRow224 6 (listGetRowInt Amat42 6)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_7 : checkWeightedRow224 7 (listGetRowInt Amat42 7)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_8 : checkWeightedRow224 8 (listGetRowInt Amat42 8)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_9 : checkWeightedRow224 9 (listGetRowInt Amat42 9)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_10 : checkWeightedRow224 10 (listGetRowInt Amat42 10)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_11 : checkWeightedRow224 11 (listGetRowInt Amat42 11)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_12 : checkWeightedRow224 12 (listGetRowInt Amat42 12)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_13 : checkWeightedRow224 13 (listGetRowInt Amat42 13)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_14 : checkWeightedRow224 14 (listGetRowInt Amat42 14)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_15 : checkWeightedRow224 15 (listGetRowInt Amat42 15)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_16 : checkWeightedRow224 16 (listGetRowInt Amat42 16)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_17 : checkWeightedRow224 17 (listGetRowInt Amat42 17)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_18 : checkWeightedRow224 18 (listGetRowInt Amat42 18)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_19 : checkWeightedRow224 19 (listGetRowInt Amat42 19)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_20 : checkWeightedRow224 20 (listGetRowInt Amat42 20)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_21 : checkWeightedRow224 21 (listGetRowInt Amat42 21)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_22 : checkWeightedRow224 22 (listGetRowInt Amat42 22)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_23 : checkWeightedRow224 23 (listGetRowInt Amat42 23)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_24 : checkWeightedRow224 24 (listGetRowInt Amat42 24)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_25 : checkWeightedRow224 25 (listGetRowInt Amat42 25)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_26 : checkWeightedRow224 26 (listGetRowInt Amat42 26)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_27 : checkWeightedRow224 27 (listGetRowInt Amat42 27)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_28 : checkWeightedRow224 28 (listGetRowInt Amat42 28)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_29 : checkWeightedRow224 29 (listGetRowInt Amat42 29)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_30 : checkWeightedRow224 30 (listGetRowInt Amat42 30)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_31 : checkWeightedRow224 31 (listGetRowInt Amat42 31)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_32 : checkWeightedRow224 32 (listGetRowInt Amat42 32)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_33 : checkWeightedRow224 33 (listGetRowInt Amat42 33)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_34 : checkWeightedRow224 34 (listGetRowInt Amat42 34)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_35 : checkWeightedRow224 35 (listGetRowInt Amat42 35)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_36 : checkWeightedRow224 36 (listGetRowInt Amat42 36)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_37 : checkWeightedRow224 37 (listGetRowInt Amat42 37)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_38 : checkWeightedRow224 38 (listGetRowInt Amat42 38)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_39 : checkWeightedRow224 39 (listGetRowInt Amat42 39)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_40 : checkWeightedRow224 40 (listGetRowInt Amat42 40)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_41 : checkWeightedRow224 41 (listGetRowInt Amat42 41)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel
private theorem row42_42 : checkWeightedRow224 42 (listGetRowInt Amat42 42)
    centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by decide +kernel

private theorem table42 :
    checkWeightedCert224 43 Amat42 centerRes42_val jacCols42_val wtInt42 boundN42 1 boundE42 1 boundD42 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((Amat42.length == 43) && (centerRes42_val.length == 43) && (jacCols42_val.length == 43) &&
      (wtInt42.length == 43) && (Amat42.all (fun r => r.length == 43)) &&
      (jacCols42_val.all (fun r => r.length == 43))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 43 := hi
  interval_cases i
  · exact row42_0
  · exact row42_1
  · exact row42_2
  · exact row42_3
  · exact row42_4
  · exact row42_5
  · exact row42_6
  · exact row42_7
  · exact row42_8
  · exact row42_9
  · exact row42_10
  · exact row42_11
  · exact row42_12
  · exact row42_13
  · exact row42_14
  · exact row42_15
  · exact row42_16
  · exact row42_17
  · exact row42_18
  · exact row42_19
  · exact row42_20
  · exact row42_21
  · exact row42_22
  · exact row42_23
  · exact row42_24
  · exact row42_25
  · exact row42_26
  · exact row42_27
  · exact row42_28
  · exact row42_29
  · exact row42_30
  · exact row42_31
  · exact row42_32
  · exact row42_33
  · exact row42_34
  · exact row42_35
  · exact row42_36
  · exact row42_37
  · exact row42_38
  · exact row42_39
  · exact row42_40
  · exact row42_41
  · exact row42_42

theorem exactRows42 :
    PrintedBounds seven42Map z0_42 yStar42
      (preconditioner 43 Amat42) ((2:ℝ)^(-60:ℤ))
      (277:ℝ) ((2:ℝ)^(-121:ℤ)) ((2:ℝ)^(-32:ℤ)) := by
  have hwt1 : ∀ i : Fin 43, ((listGetInt wtInt42 i.val : ℝ) / 1) = 1 := by
    intro i
    have hi : listGetInt wtInt42 i.val = 1 := by fin_cases i <;> decide +kernel
    rw [hi]
    norm_num
  have hCenterMem : ∀ i : Fin 43,
      (pGet centerRes42_val i.val).Mem (seven42Map z0_42 i - yStar42 i) := by
    intro i
    rw [← evalCenterRes42_eq]
    exact evalCenterRes42_sound i
  have hJacMem : ∀ z : VecN 43,
      (∀ i : Fin 43, |z i - z0_42 i| ≤ R42 * ((listGetInt wtInt42 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 43),
        (pGet (listGetRowB224 jacCols42_val k.val) p.val).Mem
          ((fderiv ℝ seven42Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hz' : ∀ i : Fin 43, |z i - z0_42 i| ≤ R42 := fun i => by
      have hi := hz i
      rw [hwt1 i, mul_one] at hi
      exact hi
    have hget : listGetRowB224 jacCols42_val k.val = jacCols42_val[k.val]'(by simp [jacCols42_val]) := by
      fin_cases k <;> rfl
    rw [hget, ← evalJacCol42_box_eq k]
    exact evalBoxJac42_sound z hz' k p
  apply printed_of_checked_rows seven42Map z0_42 yStar42
    Amat42 centerRes42_val jacCols42_val wtInt42 1 R42 boundN42 1 boundE42 1 boundD42 1
    table42 one_pos (by decide) (by decide) (by decide)
    hCenterMem hJacMem hwt1 (277:ℝ) ((2:ℝ)^(-121:ℤ)) ((2:ℝ)^(-32:ℤ))
  all_goals norm_num [boundN42, boundE42, boundD42, U224, U224R]

#print axioms exactRows42
end Ch6Upper.Seven42
