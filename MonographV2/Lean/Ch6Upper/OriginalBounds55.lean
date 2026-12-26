module

public import Ch6Upper.PublishedRowBounds
public import Ch6Upper.Eight55Analytic

/-! The three uniform bounds on the original closed 55-coordinate box. -/
@[expose] public section
namespace Ch6Upper.Eight55
open Ch6Upper.Dyadic224
set_option maxRecDepth 200000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 512

private def boundN55 : Int := 262144 * U224 - 1
private def boundE55 : Int := (2:Int) ^ 288 - 1
private def boundD55 : Int := (2:Int) ^ 446 - 1

private theorem row55_0 : checkWeightedRow224 0 (listGetRowInt Amat55 0)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_1 : checkWeightedRow224 1 (listGetRowInt Amat55 1)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_2 : checkWeightedRow224 2 (listGetRowInt Amat55 2)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_3 : checkWeightedRow224 3 (listGetRowInt Amat55 3)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_4 : checkWeightedRow224 4 (listGetRowInt Amat55 4)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_5 : checkWeightedRow224 5 (listGetRowInt Amat55 5)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_6 : checkWeightedRow224 6 (listGetRowInt Amat55 6)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_7 : checkWeightedRow224 7 (listGetRowInt Amat55 7)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_8 : checkWeightedRow224 8 (listGetRowInt Amat55 8)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_9 : checkWeightedRow224 9 (listGetRowInt Amat55 9)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_10 : checkWeightedRow224 10 (listGetRowInt Amat55 10)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_11 : checkWeightedRow224 11 (listGetRowInt Amat55 11)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_12 : checkWeightedRow224 12 (listGetRowInt Amat55 12)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_13 : checkWeightedRow224 13 (listGetRowInt Amat55 13)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_14 : checkWeightedRow224 14 (listGetRowInt Amat55 14)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_15 : checkWeightedRow224 15 (listGetRowInt Amat55 15)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_16 : checkWeightedRow224 16 (listGetRowInt Amat55 16)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_17 : checkWeightedRow224 17 (listGetRowInt Amat55 17)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_18 : checkWeightedRow224 18 (listGetRowInt Amat55 18)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_19 : checkWeightedRow224 19 (listGetRowInt Amat55 19)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_20 : checkWeightedRow224 20 (listGetRowInt Amat55 20)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_21 : checkWeightedRow224 21 (listGetRowInt Amat55 21)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_22 : checkWeightedRow224 22 (listGetRowInt Amat55 22)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_23 : checkWeightedRow224 23 (listGetRowInt Amat55 23)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_24 : checkWeightedRow224 24 (listGetRowInt Amat55 24)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_25 : checkWeightedRow224 25 (listGetRowInt Amat55 25)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_26 : checkWeightedRow224 26 (listGetRowInt Amat55 26)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_27 : checkWeightedRow224 27 (listGetRowInt Amat55 27)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_28 : checkWeightedRow224 28 (listGetRowInt Amat55 28)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_29 : checkWeightedRow224 29 (listGetRowInt Amat55 29)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_30 : checkWeightedRow224 30 (listGetRowInt Amat55 30)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_31 : checkWeightedRow224 31 (listGetRowInt Amat55 31)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_32 : checkWeightedRow224 32 (listGetRowInt Amat55 32)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_33 : checkWeightedRow224 33 (listGetRowInt Amat55 33)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_34 : checkWeightedRow224 34 (listGetRowInt Amat55 34)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_35 : checkWeightedRow224 35 (listGetRowInt Amat55 35)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_36 : checkWeightedRow224 36 (listGetRowInt Amat55 36)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_37 : checkWeightedRow224 37 (listGetRowInt Amat55 37)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_38 : checkWeightedRow224 38 (listGetRowInt Amat55 38)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_39 : checkWeightedRow224 39 (listGetRowInt Amat55 39)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_40 : checkWeightedRow224 40 (listGetRowInt Amat55 40)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_41 : checkWeightedRow224 41 (listGetRowInt Amat55 41)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_42 : checkWeightedRow224 42 (listGetRowInt Amat55 42)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_43 : checkWeightedRow224 43 (listGetRowInt Amat55 43)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_44 : checkWeightedRow224 44 (listGetRowInt Amat55 44)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_45 : checkWeightedRow224 45 (listGetRowInt Amat55 45)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_46 : checkWeightedRow224 46 (listGetRowInt Amat55 46)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_47 : checkWeightedRow224 47 (listGetRowInt Amat55 47)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_48 : checkWeightedRow224 48 (listGetRowInt Amat55 48)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_49 : checkWeightedRow224 49 (listGetRowInt Amat55 49)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_50 : checkWeightedRow224 50 (listGetRowInt Amat55 50)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_51 : checkWeightedRow224 51 (listGetRowInt Amat55 51)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_52 : checkWeightedRow224 52 (listGetRowInt Amat55 52)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_53 : checkWeightedRow224 53 (listGetRowInt Amat55 53)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel
private theorem row55_54 : checkWeightedRow224 54 (listGetRowInt Amat55 54)
    centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by decide +kernel

private theorem table55 :
    checkWeightedCert224 55 Amat55 centerRes55_val jacCols55_val wtInt55 boundN55 1 boundE55 1 boundD55 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((Amat55.length == 55) && (centerRes55_val.length == 55) && (jacCols55_val.length == 55) &&
      (wtInt55.length == 55) && (Amat55.all (fun r => r.length == 55)) &&
      (jacCols55_val.all (fun r => r.length == 55))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 55 := hi
  interval_cases i
  · exact row55_0
  · exact row55_1
  · exact row55_2
  · exact row55_3
  · exact row55_4
  · exact row55_5
  · exact row55_6
  · exact row55_7
  · exact row55_8
  · exact row55_9
  · exact row55_10
  · exact row55_11
  · exact row55_12
  · exact row55_13
  · exact row55_14
  · exact row55_15
  · exact row55_16
  · exact row55_17
  · exact row55_18
  · exact row55_19
  · exact row55_20
  · exact row55_21
  · exact row55_22
  · exact row55_23
  · exact row55_24
  · exact row55_25
  · exact row55_26
  · exact row55_27
  · exact row55_28
  · exact row55_29
  · exact row55_30
  · exact row55_31
  · exact row55_32
  · exact row55_33
  · exact row55_34
  · exact row55_35
  · exact row55_36
  · exact row55_37
  · exact row55_38
  · exact row55_39
  · exact row55_40
  · exact row55_41
  · exact row55_42
  · exact row55_43
  · exact row55_44
  · exact row55_45
  · exact row55_46
  · exact row55_47
  · exact row55_48
  · exact row55_49
  · exact row55_50
  · exact row55_51
  · exact row55_52
  · exact row55_53
  · exact row55_54

theorem exactRows55 :
    PrintedBounds eight55Map z0_55 yStar55
      (preconditioner 55 Amat55) ((2:ℝ)^(-40:ℤ))
      (262144:ℝ) ((2:ℝ)^(-160:ℤ)) ((2:ℝ)^(-2:ℤ)) := by
  have hwt1 : ∀ i : Fin 55, ((listGetInt wtInt55 i.val : ℝ) / 1) = 1 := by
    intro i
    have hi : listGetInt wtInt55 i.val = 1 := by fin_cases i <;> decide +kernel
    rw [hi]
    norm_num
  have hCenterMem : ∀ i : Fin 55,
      (pGet centerRes55_val i.val).Mem (eight55Map z0_55 i - yStar55 i) := by
    intro i
    rw [← evalCenterRes55_eq]
    exact evalCenterRes55_sound i
  have hJacMem : ∀ z : VecN 55,
      (∀ i : Fin 55, |z i - z0_55 i| ≤ R55 * ((listGetInt wtInt55 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 55),
        (pGet (listGetRowB224 jacCols55_val k.val) p.val).Mem
          ((fderiv ℝ eight55Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hz' : ∀ i : Fin 55, |z i - z0_55 i| ≤ R55 := fun i => by
      have hi := hz i
      rw [hwt1 i, mul_one] at hi
      exact hi
    have hget : listGetRowB224 jacCols55_val k.val = jacCols55_val[k.val]'(by simp [jacCols55_val]) := by
      fin_cases k <;> rfl
    rw [hget, ← evalBoxJacCol55_eq k]
    exact evalBoxJacCol55_sound z hz' k p
  apply printed_of_checked_rows eight55Map z0_55 yStar55
    Amat55 centerRes55_val jacCols55_val wtInt55 1 R55 boundN55 1 boundE55 1 boundD55 1
    table55 one_pos (by decide) (by decide) (by decide)
    hCenterMem hJacMem hwt1 (262144:ℝ) ((2:ℝ)^(-160:ℤ)) ((2:ℝ)^(-2:ℤ))
  all_goals norm_num [boundN55, boundE55, boundD55, U224, U224R]

#print axioms exactRows55
end Ch6Upper.Eight55
