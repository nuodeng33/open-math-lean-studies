module

public import Ch6Upper.PublishedRowBounds
public import Ch6Upper.Eight55HCert

/-! The three uniform bounds on the original closed 55-coordinate box. -/
@[expose] public section
namespace Ch6Upper.Eight55H
open Ch6Upper.Dyadic224
set_option maxRecDepth 200000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 512

private lemma pGet_eq_getD : ∀ (l : List B224) (i : Nat), pGet l i = l.getD i bZero
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => pGet_eq_getD xs i


private def boundNH : Int := 12500 * U224 - 1
private def boundEH : Int := (2:Int) ^ 399 - 1
private def boundDH : Int := (2:Int) ^ 447 - 1

private theorem rowH_0 : checkWeightedRow224 0 (listGetRowInt AmatH 0)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_1 : checkWeightedRow224 1 (listGetRowInt AmatH 1)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_2 : checkWeightedRow224 2 (listGetRowInt AmatH 2)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_3 : checkWeightedRow224 3 (listGetRowInt AmatH 3)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_4 : checkWeightedRow224 4 (listGetRowInt AmatH 4)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_5 : checkWeightedRow224 5 (listGetRowInt AmatH 5)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_6 : checkWeightedRow224 6 (listGetRowInt AmatH 6)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_7 : checkWeightedRow224 7 (listGetRowInt AmatH 7)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_8 : checkWeightedRow224 8 (listGetRowInt AmatH 8)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_9 : checkWeightedRow224 9 (listGetRowInt AmatH 9)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_10 : checkWeightedRow224 10 (listGetRowInt AmatH 10)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_11 : checkWeightedRow224 11 (listGetRowInt AmatH 11)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_12 : checkWeightedRow224 12 (listGetRowInt AmatH 12)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_13 : checkWeightedRow224 13 (listGetRowInt AmatH 13)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_14 : checkWeightedRow224 14 (listGetRowInt AmatH 14)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_15 : checkWeightedRow224 15 (listGetRowInt AmatH 15)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_16 : checkWeightedRow224 16 (listGetRowInt AmatH 16)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_17 : checkWeightedRow224 17 (listGetRowInt AmatH 17)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_18 : checkWeightedRow224 18 (listGetRowInt AmatH 18)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_19 : checkWeightedRow224 19 (listGetRowInt AmatH 19)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_20 : checkWeightedRow224 20 (listGetRowInt AmatH 20)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_21 : checkWeightedRow224 21 (listGetRowInt AmatH 21)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_22 : checkWeightedRow224 22 (listGetRowInt AmatH 22)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_23 : checkWeightedRow224 23 (listGetRowInt AmatH 23)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_24 : checkWeightedRow224 24 (listGetRowInt AmatH 24)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_25 : checkWeightedRow224 25 (listGetRowInt AmatH 25)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_26 : checkWeightedRow224 26 (listGetRowInt AmatH 26)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_27 : checkWeightedRow224 27 (listGetRowInt AmatH 27)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_28 : checkWeightedRow224 28 (listGetRowInt AmatH 28)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_29 : checkWeightedRow224 29 (listGetRowInt AmatH 29)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_30 : checkWeightedRow224 30 (listGetRowInt AmatH 30)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_31 : checkWeightedRow224 31 (listGetRowInt AmatH 31)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_32 : checkWeightedRow224 32 (listGetRowInt AmatH 32)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_33 : checkWeightedRow224 33 (listGetRowInt AmatH 33)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_34 : checkWeightedRow224 34 (listGetRowInt AmatH 34)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_35 : checkWeightedRow224 35 (listGetRowInt AmatH 35)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_36 : checkWeightedRow224 36 (listGetRowInt AmatH 36)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_37 : checkWeightedRow224 37 (listGetRowInt AmatH 37)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_38 : checkWeightedRow224 38 (listGetRowInt AmatH 38)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_39 : checkWeightedRow224 39 (listGetRowInt AmatH 39)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_40 : checkWeightedRow224 40 (listGetRowInt AmatH 40)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_41 : checkWeightedRow224 41 (listGetRowInt AmatH 41)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_42 : checkWeightedRow224 42 (listGetRowInt AmatH 42)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_43 : checkWeightedRow224 43 (listGetRowInt AmatH 43)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_44 : checkWeightedRow224 44 (listGetRowInt AmatH 44)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_45 : checkWeightedRow224 45 (listGetRowInt AmatH 45)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_46 : checkWeightedRow224 46 (listGetRowInt AmatH 46)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_47 : checkWeightedRow224 47 (listGetRowInt AmatH 47)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_48 : checkWeightedRow224 48 (listGetRowInt AmatH 48)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_49 : checkWeightedRow224 49 (listGetRowInt AmatH 49)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_50 : checkWeightedRow224 50 (listGetRowInt AmatH 50)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_51 : checkWeightedRow224 51 (listGetRowInt AmatH 51)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_52 : checkWeightedRow224 52 (listGetRowInt AmatH 52)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_53 : checkWeightedRow224 53 (listGetRowInt AmatH 53)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel
private theorem rowH_54 : checkWeightedRow224 54 (listGetRowInt AmatH 54)
    resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by decide +kernel

private theorem tableH :
    checkWeightedCert224 55 AmatH resH_val jacColsH_val wtIntH boundNH 1 boundEH 1 boundDH 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((AmatH.length == 55) && (resH_val.length == 55) && (jacColsH_val.length == 55) &&
      (wtIntH.length == 55) && (AmatH.all (fun r => r.length == 55)) &&
      (jacColsH_val.all (fun r => r.length == 55))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 55 := hi
  interval_cases i
  · exact rowH_0
  · exact rowH_1
  · exact rowH_2
  · exact rowH_3
  · exact rowH_4
  · exact rowH_5
  · exact rowH_6
  · exact rowH_7
  · exact rowH_8
  · exact rowH_9
  · exact rowH_10
  · exact rowH_11
  · exact rowH_12
  · exact rowH_13
  · exact rowH_14
  · exact rowH_15
  · exact rowH_16
  · exact rowH_17
  · exact rowH_18
  · exact rowH_19
  · exact rowH_20
  · exact rowH_21
  · exact rowH_22
  · exact rowH_23
  · exact rowH_24
  · exact rowH_25
  · exact rowH_26
  · exact rowH_27
  · exact rowH_28
  · exact rowH_29
  · exact rowH_30
  · exact rowH_31
  · exact rowH_32
  · exact rowH_33
  · exact rowH_34
  · exact rowH_35
  · exact rowH_36
  · exact rowH_37
  · exact rowH_38
  · exact rowH_39
  · exact rowH_40
  · exact rowH_41
  · exact rowH_42
  · exact rowH_43
  · exact rowH_44
  · exact rowH_45
  · exact rowH_46
  · exact rowH_47
  · exact rowH_48
  · exact rowH_49
  · exact rowH_50
  · exact rowH_51
  · exact rowH_52
  · exact rowH_53
  · exact rowH_54

theorem exactRowsH :
    PrintedBounds eight55HMap z0H (0 : VecN 55)
      (preconditioner 55 AmatH) ((2:ℝ)^(-26:ℤ))
      (12500:ℝ) ((2:ℝ)^(-49:ℤ)) (3/5) := by
  have hwt1 : ∀ i : Fin 55, ((listGetInt wtIntH i.val : ℝ) / 1) = 1 := by
    intro i
    have hi : listGetInt wtIntH i.val = 1 := by fin_cases i <;> decide +kernel
    rw [hi]
    norm_num
  have hCenterMem : ∀ i : Fin 55,
      (pGet resH_val i.val).Mem (eight55HMap z0H i - (0 : VecN 55) i) := by
    intro i
    have hzs : ∀ j : Fin 55, (centerBallsH.getD j.val bZero).Mem (z0H j) := by
      intro j
      have hget : centerBallsH.getD j.val bZero = ⟨listGetInt centerH j.val, 0⟩ := by
        fin_cases j <;> decide
      rw [hget]; unfold B224.Mem z0H; simp
    have hp1 := evalHBallPart1_sound hzs
    have hp2 := evalHBallPart2_sound hzs hp1
    simp only [Pi.zero_apply, sub_zero]
    have hget : pGet resH_val i.val = pGet (evalHBallPart2 centerBallsH (evalHBallPart1 centerBallsH)).out i.val := by
      rw [← evalCenterResH_eq, pGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
      simp only [Option.map_some, Option.getD_some]
    rw [hget]
    exact hp2.out i.val
  have hJacMem : ∀ z : VecN 55,
      (∀ i : Fin 55, |z i - z0H i| ≤ RH * ((listGetInt wtIntH i.val : ℝ) / 1)) →
      ∀ (k p : Fin 55),
        (pGet (listGetRowB224 jacColsH_val k.val) p.val).Mem
          ((fderiv ℝ eight55HMap z (Pi.single k 1)) p) := by
    intro z hz k p
    have hzs : ∀ j : Fin 55, (boxBallsH.getD j.val bZero).Mem (z j) := by
      intro j
      have hj := hz j
      rw [hwt1 j, mul_one] at hj
      have hget : boxBallsH.getD j.val bZero = ⟨listGetInt centerH j.val, boxRadH⟩ := by
        fin_cases j <;> decide
      rw [hget]; unfold B224.Mem
      have hrad : (boxRadH : ℝ) / U224R = RH := by unfold boxRadH RH U224R; norm_num
      rw [hrad]; exact hj
    have hp1 : HPart1Mem z boxPart1H_val := by rw [← evalBoxPart1H_eq]; exact evalHBallPart1_sound hzs
    have hp2 : HPart2Mem z boxPart2H_val := by rw [← evalBoxPart2H_eq]; exact evalHBallPart2_sound hzs hp1
    rw [← evalJacColH_eq k]
    rw [pGet_eq_getD]
    exact evalHJacCol_sound hzs hp1 hp2 k p
  apply printed_of_checked_rows eight55HMap z0H (0 : VecN 55)
    AmatH resH_val jacColsH_val wtIntH 1 RH boundNH 1 boundEH 1 boundDH 1
    tableH one_pos (by decide) (by decide) (by decide)
    hCenterMem hJacMem hwt1 (12500:ℝ) ((2:ℝ)^(-49:ℤ)) (3/5)
  all_goals norm_num [boundNH, boundEH, boundDH, U224, U224R]

#print axioms exactRowsH
end Ch6Upper.Eight55H
