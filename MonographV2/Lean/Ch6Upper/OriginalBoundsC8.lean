module

public import Ch6Upper.PublishedRowBounds
public import Ch6Upper.CubicLineCert8
public import Ch6Upper.ForwardC8

/-! The three uniform bounds on the original closed 55-coordinate box. -/
@[expose] public section
namespace Ch6Upper.CubicLine
open Ch6Upper.Dyadic224
set_option maxRecDepth 200000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 512

private def boundNC8 : Int := 512 * U224 - 1
private def boundEC8 : Int := (2:Int) ^ 298 - 1
private def boundDC8 : Int := (2:Int) ^ 446 - 1

private theorem rowC8_0 : checkWeightedRow224 0 (listGetRowInt AmatC8 0)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_1 : checkWeightedRow224 1 (listGetRowInt AmatC8 1)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_2 : checkWeightedRow224 2 (listGetRowInt AmatC8 2)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_3 : checkWeightedRow224 3 (listGetRowInt AmatC8 3)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_4 : checkWeightedRow224 4 (listGetRowInt AmatC8 4)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_5 : checkWeightedRow224 5 (listGetRowInt AmatC8 5)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_6 : checkWeightedRow224 6 (listGetRowInt AmatC8 6)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_7 : checkWeightedRow224 7 (listGetRowInt AmatC8 7)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_8 : checkWeightedRow224 8 (listGetRowInt AmatC8 8)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_9 : checkWeightedRow224 9 (listGetRowInt AmatC8 9)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_10 : checkWeightedRow224 10 (listGetRowInt AmatC8 10)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_11 : checkWeightedRow224 11 (listGetRowInt AmatC8 11)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_12 : checkWeightedRow224 12 (listGetRowInt AmatC8 12)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_13 : checkWeightedRow224 13 (listGetRowInt AmatC8 13)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_14 : checkWeightedRow224 14 (listGetRowInt AmatC8 14)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_15 : checkWeightedRow224 15 (listGetRowInt AmatC8 15)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_16 : checkWeightedRow224 16 (listGetRowInt AmatC8 16)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_17 : checkWeightedRow224 17 (listGetRowInt AmatC8 17)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_18 : checkWeightedRow224 18 (listGetRowInt AmatC8 18)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_19 : checkWeightedRow224 19 (listGetRowInt AmatC8 19)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_20 : checkWeightedRow224 20 (listGetRowInt AmatC8 20)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_21 : checkWeightedRow224 21 (listGetRowInt AmatC8 21)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_22 : checkWeightedRow224 22 (listGetRowInt AmatC8 22)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_23 : checkWeightedRow224 23 (listGetRowInt AmatC8 23)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_24 : checkWeightedRow224 24 (listGetRowInt AmatC8 24)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_25 : checkWeightedRow224 25 (listGetRowInt AmatC8 25)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_26 : checkWeightedRow224 26 (listGetRowInt AmatC8 26)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_27 : checkWeightedRow224 27 (listGetRowInt AmatC8 27)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_28 : checkWeightedRow224 28 (listGetRowInt AmatC8 28)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_29 : checkWeightedRow224 29 (listGetRowInt AmatC8 29)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_30 : checkWeightedRow224 30 (listGetRowInt AmatC8 30)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_31 : checkWeightedRow224 31 (listGetRowInt AmatC8 31)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_32 : checkWeightedRow224 32 (listGetRowInt AmatC8 32)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_33 : checkWeightedRow224 33 (listGetRowInt AmatC8 33)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_34 : checkWeightedRow224 34 (listGetRowInt AmatC8 34)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_35 : checkWeightedRow224 35 (listGetRowInt AmatC8 35)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_36 : checkWeightedRow224 36 (listGetRowInt AmatC8 36)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_37 : checkWeightedRow224 37 (listGetRowInt AmatC8 37)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_38 : checkWeightedRow224 38 (listGetRowInt AmatC8 38)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_39 : checkWeightedRow224 39 (listGetRowInt AmatC8 39)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_40 : checkWeightedRow224 40 (listGetRowInt AmatC8 40)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_41 : checkWeightedRow224 41 (listGetRowInt AmatC8 41)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_42 : checkWeightedRow224 42 (listGetRowInt AmatC8 42)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_43 : checkWeightedRow224 43 (listGetRowInt AmatC8 43)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_44 : checkWeightedRow224 44 (listGetRowInt AmatC8 44)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_45 : checkWeightedRow224 45 (listGetRowInt AmatC8 45)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_46 : checkWeightedRow224 46 (listGetRowInt AmatC8 46)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_47 : checkWeightedRow224 47 (listGetRowInt AmatC8 47)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_48 : checkWeightedRow224 48 (listGetRowInt AmatC8 48)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_49 : checkWeightedRow224 49 (listGetRowInt AmatC8 49)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_50 : checkWeightedRow224 50 (listGetRowInt AmatC8 50)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_51 : checkWeightedRow224 51 (listGetRowInt AmatC8 51)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_52 : checkWeightedRow224 52 (listGetRowInt AmatC8 52)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_53 : checkWeightedRow224 53 (listGetRowInt AmatC8 53)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel
private theorem rowC8_54 : checkWeightedRow224 54 (listGetRowInt AmatC8 54)
    resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by decide +kernel

private theorem tableC8 :
    checkWeightedCert224 55 AmatC8 resC8_val unitJacC8_val unitWtC8 boundNC8 1 boundEC8 1 boundDC8 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((AmatC8.length == 55) && (resC8_val.length == 55) && (unitJacC8_val.length == 55) &&
      (unitWtC8.length == 55) && (AmatC8.all (fun r => r.length == 55)) &&
      (unitJacC8_val.all (fun r => r.length == 55))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 55 := hi
  interval_cases i
  · exact rowC8_0
  · exact rowC8_1
  · exact rowC8_2
  · exact rowC8_3
  · exact rowC8_4
  · exact rowC8_5
  · exact rowC8_6
  · exact rowC8_7
  · exact rowC8_8
  · exact rowC8_9
  · exact rowC8_10
  · exact rowC8_11
  · exact rowC8_12
  · exact rowC8_13
  · exact rowC8_14
  · exact rowC8_15
  · exact rowC8_16
  · exact rowC8_17
  · exact rowC8_18
  · exact rowC8_19
  · exact rowC8_20
  · exact rowC8_21
  · exact rowC8_22
  · exact rowC8_23
  · exact rowC8_24
  · exact rowC8_25
  · exact rowC8_26
  · exact rowC8_27
  · exact rowC8_28
  · exact rowC8_29
  · exact rowC8_30
  · exact rowC8_31
  · exact rowC8_32
  · exact rowC8_33
  · exact rowC8_34
  · exact rowC8_35
  · exact rowC8_36
  · exact rowC8_37
  · exact rowC8_38
  · exact rowC8_39
  · exact rowC8_40
  · exact rowC8_41
  · exact rowC8_42
  · exact rowC8_43
  · exact rowC8_44
  · exact rowC8_45
  · exact rowC8_46
  · exact rowC8_47
  · exact rowC8_48
  · exact rowC8_49
  · exact rowC8_50
  · exact rowC8_51
  · exact rowC8_52
  · exact rowC8_53
  · exact rowC8_54

theorem exactRowsC8 :
    PrintedBounds cubic8Map z0C8 (0 : VecN 55)
      (preconditioner 55 AmatC8) ((2:ℝ)^(-32:ℤ))
      (512:ℝ) ((2:ℝ)^(-150:ℤ)) ((2:ℝ)^(-2:ℤ)) := by
  have hwt1 : ∀ i : Fin 55, ((listGetInt unitWtC8 i.val : ℝ) / 1) = 1 := by
    intro i
    have hi : listGetInt unitWtC8 i.val = 1 := by fin_cases i <;> decide +kernel
    rw [hi]
    norm_num
  have hCenterMem : ∀ i : Fin 55,
      (pGet resC8_val i.val).Mem (cubic8Map z0C8 i - (0 : VecN 55) i) := by
    intro i
    have hzs : ∀ j : Fin 55, (centerBallsC8.getD j.val bZero).Mem (z0C8 j) := by
      intro j
      have hget_all : ∀ k : Fin 55, centerBallsC8.getD k.val bZero = ⟨listGetInt centerC8 k.val, 0⟩ := by decide +kernel
      have hget := hget_all j
      rw [hget]; unfold B224.Mem z0C8; simp
    have hst := evalC8Ball_sound hzs
    simp only [Pi.zero_apply, sub_zero]
    have hget : pGet resC8_val i.val = pGet (evalC8Ball centerBallsC8).out i.val := by
      rw [← evalCenterResC8_eq, pGet_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
      simp only [Option.map_some, Option.getD_some]
    rw [hget]
    exact hst.out i.val
  have hJacMem : ∀ z : VecN 55,
      (∀ i : Fin 55, |z i - z0C8 i| ≤ unitRC8 * ((listGetInt unitWtC8 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 55),
        (pGet (listGetRowB224 unitJacC8_val k.val) p.val).Mem
          ((fderiv ℝ cubic8Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hzs : ∀ j : Fin 55, (unitBallsC8.getD j.val bZero).Mem (z j) := by
      intro j
      have hj := hz j
      rw [div_one] at hj
      have hget_all : ∀ k : Fin 55, unitBallsC8.getD k.val bZero = ⟨listGetInt centerC8 k.val, unitRadC8 * listGetInt unitWtC8 k.val⟩ := by decide +kernel
      have hget := hget_all j
      rw [hget]; unfold B224.Mem
      have hrad0 : (unitRadC8 : ℝ) / U224R = unitRC8 := by unfold unitRadC8 unitRC8 U224R; norm_num
      have hrad : ((unitRadC8 * listGetInt unitWtC8 j.val : Int) : ℝ) / U224R = unitRC8 * (listGetInt unitWtC8 j.val : ℝ) := by
        rw [Int.cast_mul, mul_div_right_comm, hrad0]
      rw [hrad]; exact hj
    have hst : C8Mem z unitStateC8 := by exact evalC8Ball_sound hzs
    rw [← unitColC8_eq k]
    exact evalC8JacCol_sound hzs hst k p
  apply printed_of_checked_rows cubic8Map z0C8 (0 : VecN 55)
    AmatC8 resC8_val unitJacC8_val unitWtC8 1 unitRC8 boundNC8 1 boundEC8 1 boundDC8 1
    tableC8 one_pos (by decide) (by decide) (by decide)
    hCenterMem hJacMem hwt1 (512:ℝ) ((2:ℝ)^(-150:ℤ)) ((2:ℝ)^(-2:ℤ))
  all_goals norm_num [boundNC8, boundEC8, boundDC8, U224, U224R]

#print axioms exactRowsC8
end Ch6Upper.CubicLine
