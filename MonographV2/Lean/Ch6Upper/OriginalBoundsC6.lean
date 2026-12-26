module

public import Ch6Upper.PublishedRowBounds
public import Ch6Upper.CubicLineCert6

/-! The three uniform bounds on the original closed 31-coordinate box. -/
@[expose] public section
namespace Ch6Upper.CubicLine
open Ch6Upper.Dyadic224
set_option maxRecDepth 200000
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 512

theorem exactRowsC6 :
    PrintedBounds cubic6Map z0C6 (0 : VecN 31)
      (preconditioner 31 AmatC6) ((2:ℝ)^(-23:ℤ))
      (128:ℝ) ((2:ℝ)^(-150:ℤ)) ((2:ℝ)^(-2:ℤ)) := by
  have hwt1 : ∀ i : Fin 31, ((listGetInt wtIntC6 i.val : ℝ) / 1) = 1 := by
    intro i
    have hi : listGetInt wtIntC6 i.val = 1 := by fin_cases i <;> decide +kernel
    rw [hi]
    norm_num
  have hCenterMem : ∀ i : Fin 31,
      (pGet resC6_val i.val).Mem (cubic6Map z0C6 i - (0 : VecN 31) i) := by
    intro i
    have hzs : ∀ j : Fin 31, (centerBallsC6.getD j.val bZero).Mem (z0C6 j) := by
      intro j
      have hget_all : ∀ k : Fin 31, centerBallsC6.getD k.val bZero = ⟨listGetInt centerC6 k.val, 0⟩ := by decide +kernel
      have hget := hget_all j
      rw [hget]; unfold B224.Mem z0C6; simp
    have hst := evalC6Ball_sound hzs
    simp only [Pi.zero_apply, sub_zero]
    have hget : pGet resC6_val i.val = pGet (evalC6Ball centerBallsC6).out i.val := by
      rw [← evalCenterResC6_eq, pGet_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
      simp only [Option.map_some, Option.getD_some]
    rw [hget]
    exact hst.out i.val
  have hJacMem : ∀ z : VecN 31,
      (∀ i : Fin 31, |z i - z0C6 i| ≤ RC6 * ((listGetInt wtIntC6 i.val : ℝ) / 1)) →
      ∀ (k p : Fin 31),
        (pGet (listGetRowB224 jacColsC6_val k.val) p.val).Mem
          ((fderiv ℝ cubic6Map z (Pi.single k 1)) p) := by
    intro z hz k p
    have hzs : ∀ j : Fin 31, (boxBallsC6.getD j.val bZero).Mem (z j) := by
      intro j
      have hj := hz j
      rw [div_one] at hj
      have hget_all : ∀ k : Fin 31, boxBallsC6.getD k.val bZero = ⟨listGetInt centerC6 k.val, boxRadUnitC6 * listGetInt wtIntC6 k.val⟩ := by decide +kernel
      have hget := hget_all j
      rw [hget]; unfold B224.Mem
      have hrad0 : (boxRadUnitC6 : ℝ) / U224R = RC6 := by unfold boxRadUnitC6 RC6 U224R; norm_num
      have hrad : ((boxRadUnitC6 * listGetInt wtIntC6 j.val : Int) : ℝ) / U224R = RC6 * (listGetInt wtIntC6 j.val : ℝ) := by
        rw [Int.cast_mul, mul_div_right_comm, hrad0]
      rw [hrad]; exact hj
    have hst : C6Mem z boxStateC6_val := by rw [← evalBoxStateC6_eq]; exact evalC6Ball_sound hzs
    rw [← evalJacColC6_eq k]
    exact evalC6JacCol_sound hzs hst k p
  apply printed_of_checked_rows cubic6Map z0C6 (0 : VecN 31)
    AmatC6 resC6_val jacColsC6_val wtIntC6 1 RC6 normNumC6 1 etaNumC6 1 defNumC6 1
    cubic6_cert_ok one_pos (by decide) (by decide) (by decide)
    hCenterMem hJacMem hwt1 (128:ℝ) ((2:ℝ)^(-150:ℤ)) ((2:ℝ)^(-2:ℤ))
  all_goals norm_num [normNumC6, etaNumC6, defNumC6, U224, U224R]

#print axioms exactRowsC6
end Ch6Upper.CubicLine
