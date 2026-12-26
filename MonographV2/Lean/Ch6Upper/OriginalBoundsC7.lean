module

public import Ch6Upper.PublishedRowBounds
public import Ch6Upper.CubicLineCert7
public import Ch6Upper.ForwardC7

/-! The three uniform bounds on the original closed 43-coordinate box. -/
@[expose] public section
namespace Ch6Upper.CubicLine
open Ch6Upper.Dyadic224
set_option maxRecDepth 200000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 512

private def boundNC7 : Int := 1024 * U224 - 1
private def boundEC7 : Int := (2:Int) ^ 298 - 1
private def boundDC7 : Int := (2:Int) ^ 446 - 1

private theorem rowC7_0 : checkWeightedRow224 0 (listGetRowInt AmatC7 0)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_1 : checkWeightedRow224 1 (listGetRowInt AmatC7 1)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_2 : checkWeightedRow224 2 (listGetRowInt AmatC7 2)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_3 : checkWeightedRow224 3 (listGetRowInt AmatC7 3)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_4 : checkWeightedRow224 4 (listGetRowInt AmatC7 4)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_5 : checkWeightedRow224 5 (listGetRowInt AmatC7 5)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_6 : checkWeightedRow224 6 (listGetRowInt AmatC7 6)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_7 : checkWeightedRow224 7 (listGetRowInt AmatC7 7)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_8 : checkWeightedRow224 8 (listGetRowInt AmatC7 8)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_9 : checkWeightedRow224 9 (listGetRowInt AmatC7 9)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_10 : checkWeightedRow224 10 (listGetRowInt AmatC7 10)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_11 : checkWeightedRow224 11 (listGetRowInt AmatC7 11)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_12 : checkWeightedRow224 12 (listGetRowInt AmatC7 12)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_13 : checkWeightedRow224 13 (listGetRowInt AmatC7 13)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_14 : checkWeightedRow224 14 (listGetRowInt AmatC7 14)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_15 : checkWeightedRow224 15 (listGetRowInt AmatC7 15)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_16 : checkWeightedRow224 16 (listGetRowInt AmatC7 16)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_17 : checkWeightedRow224 17 (listGetRowInt AmatC7 17)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_18 : checkWeightedRow224 18 (listGetRowInt AmatC7 18)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_19 : checkWeightedRow224 19 (listGetRowInt AmatC7 19)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_20 : checkWeightedRow224 20 (listGetRowInt AmatC7 20)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_21 : checkWeightedRow224 21 (listGetRowInt AmatC7 21)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_22 : checkWeightedRow224 22 (listGetRowInt AmatC7 22)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_23 : checkWeightedRow224 23 (listGetRowInt AmatC7 23)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_24 : checkWeightedRow224 24 (listGetRowInt AmatC7 24)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_25 : checkWeightedRow224 25 (listGetRowInt AmatC7 25)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_26 : checkWeightedRow224 26 (listGetRowInt AmatC7 26)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_27 : checkWeightedRow224 27 (listGetRowInt AmatC7 27)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_28 : checkWeightedRow224 28 (listGetRowInt AmatC7 28)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_29 : checkWeightedRow224 29 (listGetRowInt AmatC7 29)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_30 : checkWeightedRow224 30 (listGetRowInt AmatC7 30)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_31 : checkWeightedRow224 31 (listGetRowInt AmatC7 31)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_32 : checkWeightedRow224 32 (listGetRowInt AmatC7 32)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_33 : checkWeightedRow224 33 (listGetRowInt AmatC7 33)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_34 : checkWeightedRow224 34 (listGetRowInt AmatC7 34)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_35 : checkWeightedRow224 35 (listGetRowInt AmatC7 35)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_36 : checkWeightedRow224 36 (listGetRowInt AmatC7 36)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_37 : checkWeightedRow224 37 (listGetRowInt AmatC7 37)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_38 : checkWeightedRow224 38 (listGetRowInt AmatC7 38)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_39 : checkWeightedRow224 39 (listGetRowInt AmatC7 39)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_40 : checkWeightedRow224 40 (listGetRowInt AmatC7 40)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_41 : checkWeightedRow224 41 (listGetRowInt AmatC7 41)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel
private theorem rowC7_42 : checkWeightedRow224 42 (listGetRowInt AmatC7 42)
    resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by decide +kernel

private theorem tableC7 :
    checkWeightedCert224 43 AmatC7 resC7_val unitJacC7_val unitWtC7 boundNC7 1 boundEC7 1 boundDC7 1 = true := by
  unfold checkWeightedCert224
  have hlen : ((AmatC7.length == 43) && (resC7_val.length == 43) && (unitJacC7_val.length == 43) &&
      (unitWtC7.length == 43) && (AmatC7.all (fun r => r.length == 43)) &&
      (unitJacC7_val.all (fun r => r.length == 43))) = true := by decide +kernel
  simp only [hlen, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  have : i < 43 := hi
  interval_cases i
  · exact rowC7_0
  · exact rowC7_1
  · exact rowC7_2
  · exact rowC7_3
  · exact rowC7_4
  · exact rowC7_5
  · exact rowC7_6
  · exact rowC7_7
  · exact rowC7_8
  · exact rowC7_9
  · exact rowC7_10
  · exact rowC7_11
  · exact rowC7_12
  · exact rowC7_13
  · exact rowC7_14
  · exact rowC7_15
  · exact rowC7_16
  · exact rowC7_17
  · exact rowC7_18
  · exact rowC7_19
  · exact rowC7_20
  · exact rowC7_21
  · exact rowC7_22
  · exact rowC7_23
  · exact rowC7_24
  · exact rowC7_25
  · exact rowC7_26
  · exact rowC7_27
  · exact rowC7_28
  · exact rowC7_29
  · exact rowC7_30
  · exact rowC7_31
  · exact rowC7_32
  · exact rowC7_33
  · exact rowC7_34
  · exact rowC7_35
  · exact rowC7_36
  · exact rowC7_37
  · exact rowC7_38
  · exact rowC7_39
  · exact rowC7_40
  · exact rowC7_41
  · exact rowC7_42

theorem exactRowsC7 :
    PrintedBounds cubic7Map z0C7 (0 : VecN 43)
      (preconditioner 43 AmatC7) ((2:ℝ)^(-28:ℤ))
      (1024:ℝ) ((2:ℝ)^(-150:ℤ)) ((2:ℝ)^(-2:ℤ)) := by
  have hwt1 : ∀ i : Fin 43, ((listGetInt unitWtC7 i.val : ℝ) / 1) = 1 := by
    intro i
    have hi : listGetInt unitWtC7 i.val = 1 := by fin_cases i <;> decide +kernel
    rw [hi]
    norm_num
  have hCenterMem : ∀ i : Fin 43,
      (pGet resC7_val i.val).Mem (cubic7Map z0C7 i - (0 : VecN 43) i) := by
    intro i
    have hzs : ∀ j : Fin 43, (centerBallsC7.getD j.val bZero).Mem (z0C7 j) := by
      intro j
      have hget_all : ∀ k : Fin 43, centerBallsC7.getD k.val bZero = ⟨listGetInt centerC7 k.val, 0⟩ := by decide +kernel
      have hget := hget_all j
      rw [hget]; unfold B224.Mem z0C7; simp
    have hst := evalC7Ball_sound hzs
    simp only [Pi.zero_apply, sub_zero]
    have hget : pGet resC7_val i.val = pGet (evalC7Ball centerBallsC7).out i.val := by
      rw [← evalCenterResC7_eq, pGet_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
      simp only [Option.map_some, Option.getD_some]
    rw [hget]
    exact hst.out i.val
  have hJacMem : ∀ z : VecN 43,
      (∀ i : Fin 43, |z i - z0C7 i| ≤ unitRC7 * ((listGetInt unitWtC7 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 43),
        (pGet (listGetRowB224 unitJacC7_val k.val) p.val).Mem
          ((fderiv ℝ cubic7Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hzs : ∀ j : Fin 43, (unitBallsC7.getD j.val bZero).Mem (z j) := by
      intro j
      have hj := hz j
      rw [div_one] at hj
      have hget_all : ∀ k : Fin 43, unitBallsC7.getD k.val bZero = ⟨listGetInt centerC7 k.val, unitRadC7 * listGetInt unitWtC7 k.val⟩ := by decide +kernel
      have hget := hget_all j
      rw [hget]; unfold B224.Mem
      have hrad0 : (unitRadC7 : ℝ) / U224R = unitRC7 := by unfold unitRadC7 unitRC7 U224R; norm_num
      have hrad : ((unitRadC7 * listGetInt unitWtC7 j.val : Int) : ℝ) / U224R = unitRC7 * (listGetInt unitWtC7 j.val : ℝ) := by
        rw [Int.cast_mul, mul_div_right_comm, hrad0]
      rw [hrad]; exact hj
    have hst : C7Mem z unitStateC7 := by exact evalC7Ball_sound hzs
    rw [← unitColC7_eq k]
    exact evalC7JacCol_sound hzs hst k p
  apply printed_of_checked_rows cubic7Map z0C7 (0 : VecN 43)
    AmatC7 resC7_val unitJacC7_val unitWtC7 1 unitRC7 boundNC7 1 boundEC7 1 boundDC7 1
    tableC7 one_pos (by decide) (by decide) (by decide)
    hCenterMem hJacMem hwt1 (1024:ℝ) ((2:ℝ)^(-150:ℤ)) ((2:ℝ)^(-2:ℤ))
  all_goals norm_num [boundNC7, boundEC7, boundDC7, U224, U224R]

#print axioms exactRowsC7
end Ch6Upper.CubicLine
