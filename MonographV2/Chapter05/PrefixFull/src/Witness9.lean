import PrefixWordCore
open Polynomial Set Filter MF25.DoubleOrbit.Chart
open scoped Topology
namespace MF25.PrefixFreedom.Witness9
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
abbrev T := Term 73
abbrev Z := E 72
def TX : T := .x
def TOne : T := 1
theorem capTX (z:Z) : (poly TX z).natDegree≤1 := by simp [poly,TX]
theorem capTOne (z:Z) : (poly TOne z).natDegree≤0 := by simp [poly,TOne,Term.ev]
theorem zero_cap (z:Z) (N:ℕ) : (poly (0:T) z).natDegree≤N := by simp [poly,Term.ev]
theorem zero_mem {z:Z} {V:Space ℝ} : poly (0:T) z ∈ V := by simp [poly,Term.ev]
def W0 (_:Z) : Space ℝ := inputs ℝ

def TL1 : T := ((0 : T))

def TR1 : T := ((0 : T))

def TRaw1 : T := (TX+TL1)*(TX+TR1)

def TG1 : T := TRaw1

def W1 (z:Z) : Space ℝ := adjoin (W0 z) (poly TRaw1 z)

theorem capTL1 (z:Z) : (poly TL1 z).natDegree≤0 := by
  unfold TL1
  exact zero_cap z 0

theorem capTR1 (z:Z) : (poly TR1 z).natDegree≤0 := by
  unfold TR1
  exact zero_cap z 0

theorem capTRaw1 (z:Z) : (poly TRaw1 z).natDegree≤2 := by
  unfold TRaw1
  exact deg_mul (deg_add (capTX z) ((capTL1 z).trans (by decide : 0≤1))) (deg_add (capTX z) ((capTR1 z).trans (by decide : 0≤1)))

theorem capTG1 (z:Z) : (poly TG1 z).natDegree≤2 := capTRaw1 z

def TL2 : T := ((0 : T) + (entry ((11, some 0) : Key 72) * TX))

def TR2 : T := ((0 : T) + (entry ((114, some 1) : Key 72) * TX))

def TRaw2 : T := (TG1+TL2)*(TG1+TR2)

def TG2 : T := TRaw2

def W2 (z:Z) : Space ℝ := adjoin (W1 z) (poly TRaw2 z)

theorem capTL2 (z:Z) : (poly TL2 z).natDegree≤1 := by
  unfold TL2
  exact deg_add (zero_cap z 1) (deg_weighted ((11, some 0) : Key 72) ((capTX z).trans (by decide : 1≤1)))

theorem capTR2 (z:Z) : (poly TR2 z).natDegree≤1 := by
  unfold TR2
  exact deg_add (zero_cap z 1) (deg_weighted ((114, some 1) : Key 72) ((capTX z).trans (by decide : 1≤1)))

theorem capTRaw2 (z:Z) : (poly TRaw2 z).natDegree≤4 := by
  unfold TRaw2
  exact deg_mul (deg_add (capTG1 z) ((capTL2 z).trans (by decide : 1≤2))) (deg_add (capTG1 z) ((capTR2 z).trans (by decide : 1≤2)))

theorem capTG2 (z:Z) : (poly TG2 z).natDegree≤4 := capTRaw2 z

def TL3 : T := ((0 : T) + (entry ((85, some 2) : Key 72) * TX) + (entry ((57, some 3) : Key 72) * TG1))

def TR3 : T := ((0 : T) + (entry ((97, some 4) : Key 72) * TX) + (entry ((8, some 5) : Key 72) * TG1))

def TRaw3 : T := (TG2+TL3)*(TG2+TR3)

def TG3 : T := TRaw3

def W3 (z:Z) : Space ℝ := adjoin (W2 z) (poly TRaw3 z)

theorem capTL3 (z:Z) : (poly TL3 z).natDegree≤2 := by
  unfold TL3
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((85, some 2) : Key 72) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((57, some 3) : Key 72) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTR3 (z:Z) : (poly TR3 z).natDegree≤2 := by
  unfold TR3
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((97, some 4) : Key 72) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((8, some 5) : Key 72) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTRaw3 (z:Z) : (poly TRaw3 z).natDegree≤8 := by
  unfold TRaw3
  exact deg_mul (deg_add (capTG2 z) ((capTL3 z).trans (by decide : 2≤4))) (deg_add (capTG2 z) ((capTR3 z).trans (by decide : 2≤4)))

theorem capTG3 (z:Z) : (poly TG3 z).natDegree≤8 := capTRaw3 z

def TL4 : T := ((0 : T) + (entry ((4, none) : Key 72) * TX) + (entry ((28, none) : Key 72) * TG1) + (entry ((63, none) : Key 72) * TG2))

def TR4 : T := ((0 : T))

def TRaw4 : T := (TG3+TL4)*(TX+TR4)

def TG4 : T := TRaw4

def W4 (z:Z) : Space ℝ := adjoin (W3 z) (poly TRaw4 z)

theorem capTL4 (z:Z) : (poly TL4 z).natDegree≤4 := by
  unfold TL4
  exact deg_add (deg_add (deg_add (zero_cap z 4) (deg_weighted ((4, none) : Key 72) ((capTX z).trans (by decide : 1≤4)))) (deg_weighted ((28, none) : Key 72) ((capTG1 z).trans (by decide : 2≤4)))) (deg_weighted ((63, none) : Key 72) ((capTG2 z).trans (by decide : 4≤4)))

theorem capTR4 (z:Z) : (poly TR4 z).natDegree≤0 := by
  unfold TR4
  exact zero_cap z 0

theorem capTRaw4 (z:Z) : (poly TRaw4 z).natDegree≤9 := by
  unfold TRaw4
  exact deg_mul (deg_add (capTG3 z) ((capTL4 z).trans (by decide : 4≤8))) (deg_add (capTX z) ((capTR4 z).trans (by decide : 0≤1)))

theorem capTG4 (z:Z) : (poly TG4 z).natDegree≤9 := capTRaw4 z

def TL5 : T := ((0 : T) + (entry ((1, some 6) : Key 72) * TX) + (entry ((114, some 7) : Key 72) * TG1) + (entry ((83, some 8) : Key 72) * TG2) + (entry ((31, some 9) : Key 72) * TG3))

def TR5 : T := ((0 : T) + (entry ((82, some 10) : Key 72) * TX) + (entry ((25, some 11) : Key 72) * TG1) + (entry ((42, some 12) : Key 72) * TG2) + (entry ((28, some 13) : Key 72) * TG3))

def TRaw5 : T := (TG4+TL5)*(TG4+TR5)

def TG5 : T := TRaw5

def W5 (z:Z) : Space ℝ := adjoin (W4 z) (poly TRaw5 z)

theorem capTL5 (z:Z) : (poly TL5 z).natDegree≤8 := by
  unfold TL5
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 8) (deg_weighted ((1, some 6) : Key 72) ((capTX z).trans (by decide : 1≤8)))) (deg_weighted ((114, some 7) : Key 72) ((capTG1 z).trans (by decide : 2≤8)))) (deg_weighted ((83, some 8) : Key 72) ((capTG2 z).trans (by decide : 4≤8)))) (deg_weighted ((31, some 9) : Key 72) ((capTG3 z).trans (by decide : 8≤8)))

theorem capTR5 (z:Z) : (poly TR5 z).natDegree≤8 := by
  unfold TR5
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 8) (deg_weighted ((82, some 10) : Key 72) ((capTX z).trans (by decide : 1≤8)))) (deg_weighted ((25, some 11) : Key 72) ((capTG1 z).trans (by decide : 2≤8)))) (deg_weighted ((42, some 12) : Key 72) ((capTG2 z).trans (by decide : 4≤8)))) (deg_weighted ((28, some 13) : Key 72) ((capTG3 z).trans (by decide : 8≤8)))

theorem capTRaw5 (z:Z) : (poly TRaw5 z).natDegree≤18 := by
  unfold TRaw5
  exact deg_mul (deg_add (capTG4 z) ((capTL5 z).trans (by decide : 8≤9))) (deg_add (capTG4 z) ((capTR5 z).trans (by decide : 8≤9)))

theorem capTG5 (z:Z) : (poly TG5 z).natDegree≤18 := capTRaw5 z

def TL6 : T := ((0 : T) + (entry ((13, some 14) : Key 72) * TX) + (entry ((81, some 15) : Key 72) * TG1) + (entry ((115, some 16) : Key 72) * TG2) + (entry ((26, some 17) : Key 72) * TG3))

def TR6 : T := ((0 : T) + (entry ((102, some 18) : Key 72) * TX) + (entry ((42, some 19) : Key 72) * TG1) + (entry ((59, some 20) : Key 72) * TG2) + (entry ((100, some 21) : Key 72) * TG3))

def TRaw6 : T := (TG4+TL6)*(TG4+TR6)

def TG6 : T := TRaw6-TG5

def W6 (z:Z) : Space ℝ := adjoin (W5 z) (poly TRaw6 z)

theorem capTL6 (z:Z) : (poly TL6 z).natDegree≤8 := by
  unfold TL6
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 8) (deg_weighted ((13, some 14) : Key 72) ((capTX z).trans (by decide : 1≤8)))) (deg_weighted ((81, some 15) : Key 72) ((capTG1 z).trans (by decide : 2≤8)))) (deg_weighted ((115, some 16) : Key 72) ((capTG2 z).trans (by decide : 4≤8)))) (deg_weighted ((26, some 17) : Key 72) ((capTG3 z).trans (by decide : 8≤8)))

theorem capTR6 (z:Z) : (poly TR6 z).natDegree≤8 := by
  unfold TR6
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 8) (deg_weighted ((102, some 18) : Key 72) ((capTX z).trans (by decide : 1≤8)))) (deg_weighted ((42, some 19) : Key 72) ((capTG1 z).trans (by decide : 2≤8)))) (deg_weighted ((59, some 20) : Key 72) ((capTG2 z).trans (by decide : 4≤8)))) (deg_weighted ((100, some 21) : Key 72) ((capTG3 z).trans (by decide : 8≤8)))

theorem capTRaw6 (z:Z) : (poly TRaw6 z).natDegree≤18 := by
  unfold TRaw6
  exact deg_mul (deg_add (capTG4 z) ((capTL6 z).trans (by decide : 8≤9))) (deg_add (capTG4 z) ((capTR6 z).trans (by decide : 8≤9)))

theorem capTG6 (z:Z) : (poly TG6 z).natDegree≤17 := by
  change (poly ((TG4+TL6)*(TG4+TR6)-(TG4+TL5)*(TG4+TR5)) z).natDegree≤17
  exact deg_repeated TG4 TG4 TL6 TR6 TL5 TR5 z (capTG4 z) (capTG4 z) (capTL6 z) ((capTL5 z).trans (by decide : 8≤8)) (capTR6 z) ((capTR5 z).trans (by decide : 8≤8)) (by decide) (by decide) (by decide)

def TL7 : T := ((0 : T) + (entry ((11, some 22) : Key 72) * TX) + (entry ((89, some 23) : Key 72) * TG1) + (entry ((66, some 24) : Key 72) * TG2) + (entry ((0, some 25) : Key 72) * TG3) + (entry ((33, some 26) : Key 72) * TG4) + (entry ((79, some 27) : Key 72) * TG6))

def TR7 : T := ((0 : T) + (entry ((113, some 28) : Key 72) * TX) + (entry ((76, some 29) : Key 72) * TG1) + (entry ((118, some 30) : Key 72) * TG2) + (entry ((40, some 31) : Key 72) * TG3) + (entry ((54, some 32) : Key 72) * TG4) + (entry ((52, some 33) : Key 72) * TG6))

def TRaw7 : T := (TG5+TL7)*(TG5+TR7)

def TG7 : T := TRaw7

def W7 (z:Z) : Space ℝ := adjoin (W6 z) (poly TRaw7 z)

theorem capTL7 (z:Z) : (poly TL7 z).natDegree≤17 := by
  unfold TL7
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 17) (deg_weighted ((11, some 22) : Key 72) ((capTX z).trans (by decide : 1≤17)))) (deg_weighted ((89, some 23) : Key 72) ((capTG1 z).trans (by decide : 2≤17)))) (deg_weighted ((66, some 24) : Key 72) ((capTG2 z).trans (by decide : 4≤17)))) (deg_weighted ((0, some 25) : Key 72) ((capTG3 z).trans (by decide : 8≤17)))) (deg_weighted ((33, some 26) : Key 72) ((capTG4 z).trans (by decide : 9≤17)))) (deg_weighted ((79, some 27) : Key 72) ((capTG6 z).trans (by decide : 17≤17)))

theorem capTR7 (z:Z) : (poly TR7 z).natDegree≤17 := by
  unfold TR7
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 17) (deg_weighted ((113, some 28) : Key 72) ((capTX z).trans (by decide : 1≤17)))) (deg_weighted ((76, some 29) : Key 72) ((capTG1 z).trans (by decide : 2≤17)))) (deg_weighted ((118, some 30) : Key 72) ((capTG2 z).trans (by decide : 4≤17)))) (deg_weighted ((40, some 31) : Key 72) ((capTG3 z).trans (by decide : 8≤17)))) (deg_weighted ((54, some 32) : Key 72) ((capTG4 z).trans (by decide : 9≤17)))) (deg_weighted ((52, some 33) : Key 72) ((capTG6 z).trans (by decide : 17≤17)))

theorem capTRaw7 (z:Z) : (poly TRaw7 z).natDegree≤36 := by
  unfold TRaw7
  exact deg_mul (deg_add (capTG5 z) ((capTL7 z).trans (by decide : 17≤18))) (deg_add (capTG5 z) ((capTR7 z).trans (by decide : 17≤18)))

theorem capTG7 (z:Z) : (poly TG7 z).natDegree≤36 := capTRaw7 z

def TL8 : T := ((0 : T) + (entry ((0, some 34) : Key 72) * TX) + (entry ((119, some 35) : Key 72) * TG1) + (entry ((19, some 36) : Key 72) * TG2) + (entry ((72, some 37) : Key 72) * TG3) + (entry ((84, some 38) : Key 72) * TG4) + (entry ((30, some 39) : Key 72) * TG6))

def TR8 : T := ((0 : T) + (entry ((61, some 40) : Key 72) * TX) + (entry ((37, some 41) : Key 72) * TG1) + (entry ((27, some 42) : Key 72) * TG2) + (entry ((13, some 43) : Key 72) * TG3) + (entry ((60, some 44) : Key 72) * TG4) + (entry ((95, some 45) : Key 72) * TG6))

def TRaw8 : T := (TG5+TL8)*(TG5+TR8)

def TG8 : T := TRaw8-TG7

def W8 (z:Z) : Space ℝ := adjoin (W7 z) (poly TRaw8 z)

theorem capTL8 (z:Z) : (poly TL8 z).natDegree≤17 := by
  unfold TL8
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 17) (deg_weighted ((0, some 34) : Key 72) ((capTX z).trans (by decide : 1≤17)))) (deg_weighted ((119, some 35) : Key 72) ((capTG1 z).trans (by decide : 2≤17)))) (deg_weighted ((19, some 36) : Key 72) ((capTG2 z).trans (by decide : 4≤17)))) (deg_weighted ((72, some 37) : Key 72) ((capTG3 z).trans (by decide : 8≤17)))) (deg_weighted ((84, some 38) : Key 72) ((capTG4 z).trans (by decide : 9≤17)))) (deg_weighted ((30, some 39) : Key 72) ((capTG6 z).trans (by decide : 17≤17)))

theorem capTR8 (z:Z) : (poly TR8 z).natDegree≤17 := by
  unfold TR8
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 17) (deg_weighted ((61, some 40) : Key 72) ((capTX z).trans (by decide : 1≤17)))) (deg_weighted ((37, some 41) : Key 72) ((capTG1 z).trans (by decide : 2≤17)))) (deg_weighted ((27, some 42) : Key 72) ((capTG2 z).trans (by decide : 4≤17)))) (deg_weighted ((13, some 43) : Key 72) ((capTG3 z).trans (by decide : 8≤17)))) (deg_weighted ((60, some 44) : Key 72) ((capTG4 z).trans (by decide : 9≤17)))) (deg_weighted ((95, some 45) : Key 72) ((capTG6 z).trans (by decide : 17≤17)))

theorem capTRaw8 (z:Z) : (poly TRaw8 z).natDegree≤36 := by
  unfold TRaw8
  exact deg_mul (deg_add (capTG5 z) ((capTL8 z).trans (by decide : 17≤18))) (deg_add (capTG5 z) ((capTR8 z).trans (by decide : 17≤18)))

theorem capTG8 (z:Z) : (poly TG8 z).natDegree≤35 := by
  change (poly ((TG5+TL8)*(TG5+TR8)-(TG5+TL7)*(TG5+TR7)) z).natDegree≤35
  exact deg_repeated TG5 TG5 TL8 TR8 TL7 TR7 z (capTG5 z) (capTG5 z) (capTL8 z) ((capTL7 z).trans (by decide : 17≤17)) (capTR8 z) ((capTR7 z).trans (by decide : 17≤17)) (by decide) (by decide) (by decide)

def TL9 : T := ((0 : T) + (entry ((43, some 46) : Key 72) * TX) + (entry ((61, some 47) : Key 72) * TG1) + (entry ((113, some 48) : Key 72) * TG2) + (entry ((43, some 49) : Key 72) * TG3) + (entry ((123, some 50) : Key 72) * TG4) + (entry ((105, some 51) : Key 72) * TG6) + (entry ((12, some 52) : Key 72) * TG5) + (entry ((36, some 53) : Key 72) * TG8))

def TR9 : T := ((0 : T) + (entry ((70, some 54) : Key 72) * TX) + (entry ((125, some 55) : Key 72) * TG1) + (entry ((87, some 56) : Key 72) * TG2) + (entry ((55, some 57) : Key 72) * TG3) + (entry ((57, some 58) : Key 72) * TG4) + (entry ((107, some 59) : Key 72) * TG6) + (entry ((101, some 60) : Key 72) * TG5) + (entry ((111, some 61) : Key 72) * TG8))

def TRaw9 : T := (TG7+TL9)*(TG7+TR9)

def TG9 : T := TRaw9

def W9 (z:Z) : Space ℝ := adjoin (W8 z) (poly TRaw9 z)

theorem capTL9 (z:Z) : (poly TL9 z).natDegree≤35 := by
  unfold TL9
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 35) (deg_weighted ((43, some 46) : Key 72) ((capTX z).trans (by decide : 1≤35)))) (deg_weighted ((61, some 47) : Key 72) ((capTG1 z).trans (by decide : 2≤35)))) (deg_weighted ((113, some 48) : Key 72) ((capTG2 z).trans (by decide : 4≤35)))) (deg_weighted ((43, some 49) : Key 72) ((capTG3 z).trans (by decide : 8≤35)))) (deg_weighted ((123, some 50) : Key 72) ((capTG4 z).trans (by decide : 9≤35)))) (deg_weighted ((105, some 51) : Key 72) ((capTG6 z).trans (by decide : 17≤35)))) (deg_weighted ((12, some 52) : Key 72) ((capTG5 z).trans (by decide : 18≤35)))) (deg_weighted ((36, some 53) : Key 72) ((capTG8 z).trans (by decide : 35≤35)))

theorem capTR9 (z:Z) : (poly TR9 z).natDegree≤35 := by
  unfold TR9
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 35) (deg_weighted ((70, some 54) : Key 72) ((capTX z).trans (by decide : 1≤35)))) (deg_weighted ((125, some 55) : Key 72) ((capTG1 z).trans (by decide : 2≤35)))) (deg_weighted ((87, some 56) : Key 72) ((capTG2 z).trans (by decide : 4≤35)))) (deg_weighted ((55, some 57) : Key 72) ((capTG3 z).trans (by decide : 8≤35)))) (deg_weighted ((57, some 58) : Key 72) ((capTG4 z).trans (by decide : 9≤35)))) (deg_weighted ((107, some 59) : Key 72) ((capTG6 z).trans (by decide : 17≤35)))) (deg_weighted ((101, some 60) : Key 72) ((capTG5 z).trans (by decide : 18≤35)))) (deg_weighted ((111, some 61) : Key 72) ((capTG8 z).trans (by decide : 35≤35)))

theorem capTRaw9 (z:Z) : (poly TRaw9 z).natDegree≤72 := by
  unfold TRaw9
  exact deg_mul (deg_add (capTG7 z) ((capTL9 z).trans (by decide : 35≤36))) (deg_add (capTG7 z) ((capTR9 z).trans (by decide : 35≤36)))

theorem capTG9 (z:Z) : (poly TG9 z).natDegree≤72 := capTRaw9 z

def output : T := ((0 : T) + (entry ((122, some 62) : Key 72) * TX) + (entry ((100, some 63) : Key 72) * TG1) + (entry ((126, some 64) : Key 72) * TG2) + (entry ((76, some 65) : Key 72) * TG3) + (entry ((24, some 66) : Key 72) * TG4) + (entry ((110, some 67) : Key 72) * TG5) + (entry ((22, some 68) : Key 72) * TG6) + (entry ((42, some 69) : Key 72) * TG7) + (entry ((18, some 70) : Key 72) * TG8) + (entry ((2, some 71) : Key 72) * TG9) + (entry ((0, some 72) : Key 72) * TOne))

theorem output_cap (z:Z) : (poly output z).natDegree≤72 := by
  unfold output
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 72) (deg_weighted ((122, some 62) : Key 72) ((capTX z).trans (by decide : 1≤72)))) (deg_weighted ((100, some 63) : Key 72) ((capTG1 z).trans (by decide : 2≤72)))) (deg_weighted ((126, some 64) : Key 72) ((capTG2 z).trans (by decide : 4≤72)))) (deg_weighted ((76, some 65) : Key 72) ((capTG3 z).trans (by decide : 8≤72)))) (deg_weighted ((24, some 66) : Key 72) ((capTG4 z).trans (by decide : 9≤72)))) (deg_weighted ((110, some 67) : Key 72) ((capTG5 z).trans (by decide : 18≤72)))) (deg_weighted ((22, some 68) : Key 72) ((capTG6 z).trans (by decide : 17≤72)))) (deg_weighted ((42, some 69) : Key 72) ((capTG7 z).trans (by decide : 36≤72)))) (deg_weighted ((18, some 70) : Key 72) ((capTG8 z).trans (by decide : 35≤72)))) (deg_weighted ((2, some 71) : Key 72) ((capTG9 z).trans (by decide : 72≤72)))) (deg_weighted ((0, some 72) : Key 72) ((capTOne z).trans (by decide : 0≤72)))

theorem actual (z:Z) : Capped 72 (inputs ℝ) 9 (poly output z) ∧ Capped 72 (W4 z) 5 (poly output z) := by

  have M0_0 : poly TOne z ∈ W0 z := by
    change (1:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have M0_1 : poly TX z ∈ W0 z := by
    change (X:ℝ[X])∈inputs ℝ
    exact Submodule.subset_span (by simp)

  have ML1 : poly TL1 z ∈ W0 z := by
    unfold TL1
    exact zero_mem (z:=z) (V:=W0 z)

  have MR1 : poly TR1 z ∈ W0 z := by
    unfold TR1
    exact zero_mem (z:=z) (V:=W0 z)

  have FL1 : poly (TX+TL1) z ∈ W0 z := mem_add M0_1 ML1

  have FR1 : poly (TX+TR1) z ∈ W0 z := mem_add M0_1 MR1

  have M1_0 : poly TOne z ∈ W1 z := old_mem M0_0

  have M1_1 : poly TX z ∈ W1 z := old_mem M0_1

  have M1_2 : poly TG1 z ∈ W1 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W0 z) (poly TRaw1 z)

  have ML2 : poly TL2 z ∈ W1 z := by
    unfold TL2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 72) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 72) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 72) M2_1)) (mem_weighted ((57, some 3) : Key 72) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 72) M2_1)) (mem_weighted ((8, some 5) : Key 72) M2_2)

  have FL3 : poly (TG2+TL3) z ∈ W2 z := mem_add M2_4 ML3

  have FR3 : poly (TG2+TR3) z ∈ W2 z := mem_add M2_4 MR3

  have M3_0 : poly TOne z ∈ W3 z := old_mem M2_0

  have M3_1 : poly TX z ∈ W3 z := old_mem M2_1

  have M3_2 : poly TG1 z ∈ W3 z := old_mem M2_2

  have M3_4 : poly TG2 z ∈ W3 z := old_mem M2_4

  have M3_8 : poly TG3 z ∈ W3 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W2 z) (poly TRaw3 z)

  have ML4 : poly TL4 z ∈ W3 z := by
    unfold TL4
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((4, none) : Key 72) M3_1)) (mem_weighted ((28, none) : Key 72) M3_2)) (mem_weighted ((63, none) : Key 72) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact zero_mem (z:=z) (V:=W3 z)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_8 ML4

  have FR4 : poly (TX+TR4) z ∈ W3 z := mem_add M3_1 MR4

  have M4_0 : poly TOne z ∈ W4 z := old_mem M3_0

  have M4_1 : poly TX z ∈ W4 z := old_mem M3_1

  have M4_2 : poly TG1 z ∈ W4 z := old_mem M3_2

  have M4_4 : poly TG2 z ∈ W4 z := old_mem M3_4

  have M4_8 : poly TG3 z ∈ W4 z := old_mem M3_8

  have M4_9 : poly TG4 z ∈ W4 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W3 z) (poly TRaw4 z)

  have ML5 : poly TL5 z ∈ W4 z := by
    unfold TL5
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W4 z)) (mem_weighted ((1, some 6) : Key 72) M4_1)) (mem_weighted ((114, some 7) : Key 72) M4_2)) (mem_weighted ((83, some 8) : Key 72) M4_4)) (mem_weighted ((31, some 9) : Key 72) M4_8)

  have MR5 : poly TR5 z ∈ W4 z := by
    unfold TR5
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W4 z)) (mem_weighted ((82, some 10) : Key 72) M4_1)) (mem_weighted ((25, some 11) : Key 72) M4_2)) (mem_weighted ((42, some 12) : Key 72) M4_4)) (mem_weighted ((28, some 13) : Key 72) M4_8)

  have FL5 : poly (TG4+TL5) z ∈ W4 z := mem_add M4_9 ML5

  have FR5 : poly (TG4+TR5) z ∈ W4 z := mem_add M4_9 MR5

  have M5_0 : poly TOne z ∈ W5 z := old_mem M4_0

  have M5_1 : poly TX z ∈ W5 z := old_mem M4_1

  have M5_2 : poly TG1 z ∈ W5 z := old_mem M4_2

  have M5_4 : poly TG2 z ∈ W5 z := old_mem M4_4

  have M5_8 : poly TG3 z ∈ W5 z := old_mem M4_8

  have M5_9 : poly TG4 z ∈ W5 z := old_mem M4_9

  have M5_18 : poly TG5 z ∈ W5 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W4 z) (poly TRaw5 z)

  have ML6 : poly TL6 z ∈ W5 z := by
    unfold TL6
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W5 z)) (mem_weighted ((13, some 14) : Key 72) M5_1)) (mem_weighted ((81, some 15) : Key 72) M5_2)) (mem_weighted ((115, some 16) : Key 72) M5_4)) (mem_weighted ((26, some 17) : Key 72) M5_8)

  have MR6 : poly TR6 z ∈ W5 z := by
    unfold TR6
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W5 z)) (mem_weighted ((102, some 18) : Key 72) M5_1)) (mem_weighted ((42, some 19) : Key 72) M5_2)) (mem_weighted ((59, some 20) : Key 72) M5_4)) (mem_weighted ((100, some 21) : Key 72) M5_8)

  have FL6 : poly (TG4+TL6) z ∈ W5 z := mem_add M5_9 ML6

  have FR6 : poly (TG4+TR6) z ∈ W5 z := mem_add M5_9 MR6

  have M6_0 : poly TOne z ∈ W6 z := old_mem M5_0

  have M6_1 : poly TX z ∈ W6 z := old_mem M5_1

  have M6_2 : poly TG1 z ∈ W6 z := old_mem M5_2

  have M6_4 : poly TG2 z ∈ W6 z := old_mem M5_4

  have M6_8 : poly TG3 z ∈ W6 z := old_mem M5_8

  have M6_9 : poly TG4 z ∈ W6 z := old_mem M5_9

  have M6_18 : poly TG5 z ∈ W6 z := old_mem M5_18

  have M6_17 : poly TG6 z ∈ W6 z := by
    change poly (TRaw6-TG5) z ∈ W6 z
    rw [poly_sub']
    exact (W6 z).sub_mem (BudgetAsymptotics.Circuit.new_mem (W5 z) (poly TRaw6 z)) M6_18

  have ML7 : poly TL7 z ∈ W6 z := by
    unfold TL7
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W6 z)) (mem_weighted ((11, some 22) : Key 72) M6_1)) (mem_weighted ((89, some 23) : Key 72) M6_2)) (mem_weighted ((66, some 24) : Key 72) M6_4)) (mem_weighted ((0, some 25) : Key 72) M6_8)) (mem_weighted ((33, some 26) : Key 72) M6_9)) (mem_weighted ((79, some 27) : Key 72) M6_17)

  have MR7 : poly TR7 z ∈ W6 z := by
    unfold TR7
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W6 z)) (mem_weighted ((113, some 28) : Key 72) M6_1)) (mem_weighted ((76, some 29) : Key 72) M6_2)) (mem_weighted ((118, some 30) : Key 72) M6_4)) (mem_weighted ((40, some 31) : Key 72) M6_8)) (mem_weighted ((54, some 32) : Key 72) M6_9)) (mem_weighted ((52, some 33) : Key 72) M6_17)

  have FL7 : poly (TG5+TL7) z ∈ W6 z := mem_add M6_18 ML7

  have FR7 : poly (TG5+TR7) z ∈ W6 z := mem_add M6_18 MR7

  have M7_0 : poly TOne z ∈ W7 z := old_mem M6_0

  have M7_1 : poly TX z ∈ W7 z := old_mem M6_1

  have M7_2 : poly TG1 z ∈ W7 z := old_mem M6_2

  have M7_4 : poly TG2 z ∈ W7 z := old_mem M6_4

  have M7_8 : poly TG3 z ∈ W7 z := old_mem M6_8

  have M7_9 : poly TG4 z ∈ W7 z := old_mem M6_9

  have M7_18 : poly TG5 z ∈ W7 z := old_mem M6_18

  have M7_17 : poly TG6 z ∈ W7 z := old_mem M6_17

  have M7_36 : poly TG7 z ∈ W7 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W6 z) (poly TRaw7 z)

  have ML8 : poly TL8 z ∈ W7 z := by
    unfold TL8
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W7 z)) (mem_weighted ((0, some 34) : Key 72) M7_1)) (mem_weighted ((119, some 35) : Key 72) M7_2)) (mem_weighted ((19, some 36) : Key 72) M7_4)) (mem_weighted ((72, some 37) : Key 72) M7_8)) (mem_weighted ((84, some 38) : Key 72) M7_9)) (mem_weighted ((30, some 39) : Key 72) M7_17)

  have MR8 : poly TR8 z ∈ W7 z := by
    unfold TR8
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W7 z)) (mem_weighted ((61, some 40) : Key 72) M7_1)) (mem_weighted ((37, some 41) : Key 72) M7_2)) (mem_weighted ((27, some 42) : Key 72) M7_4)) (mem_weighted ((13, some 43) : Key 72) M7_8)) (mem_weighted ((60, some 44) : Key 72) M7_9)) (mem_weighted ((95, some 45) : Key 72) M7_17)

  have FL8 : poly (TG5+TL8) z ∈ W7 z := mem_add M7_18 ML8

  have FR8 : poly (TG5+TR8) z ∈ W7 z := mem_add M7_18 MR8

  have M8_0 : poly TOne z ∈ W8 z := old_mem M7_0

  have M8_1 : poly TX z ∈ W8 z := old_mem M7_1

  have M8_2 : poly TG1 z ∈ W8 z := old_mem M7_2

  have M8_4 : poly TG2 z ∈ W8 z := old_mem M7_4

  have M8_8 : poly TG3 z ∈ W8 z := old_mem M7_8

  have M8_9 : poly TG4 z ∈ W8 z := old_mem M7_9

  have M8_18 : poly TG5 z ∈ W8 z := old_mem M7_18

  have M8_17 : poly TG6 z ∈ W8 z := old_mem M7_17

  have M8_36 : poly TG7 z ∈ W8 z := old_mem M7_36

  have M8_35 : poly TG8 z ∈ W8 z := by
    change poly (TRaw8-TG7) z ∈ W8 z
    rw [poly_sub']
    exact (W8 z).sub_mem (BudgetAsymptotics.Circuit.new_mem (W7 z) (poly TRaw8 z)) M8_36

  have ML9 : poly TL9 z ∈ W8 z := by
    unfold TL9
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W8 z)) (mem_weighted ((43, some 46) : Key 72) M8_1)) (mem_weighted ((61, some 47) : Key 72) M8_2)) (mem_weighted ((113, some 48) : Key 72) M8_4)) (mem_weighted ((43, some 49) : Key 72) M8_8)) (mem_weighted ((123, some 50) : Key 72) M8_9)) (mem_weighted ((105, some 51) : Key 72) M8_17)) (mem_weighted ((12, some 52) : Key 72) M8_18)) (mem_weighted ((36, some 53) : Key 72) M8_35)

  have MR9 : poly TR9 z ∈ W8 z := by
    unfold TR9
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W8 z)) (mem_weighted ((70, some 54) : Key 72) M8_1)) (mem_weighted ((125, some 55) : Key 72) M8_2)) (mem_weighted ((87, some 56) : Key 72) M8_4)) (mem_weighted ((55, some 57) : Key 72) M8_8)) (mem_weighted ((57, some 58) : Key 72) M8_9)) (mem_weighted ((107, some 59) : Key 72) M8_17)) (mem_weighted ((101, some 60) : Key 72) M8_18)) (mem_weighted ((111, some 61) : Key 72) M8_35)

  have FL9 : poly (TG7+TL9) z ∈ W8 z := mem_add M8_36 ML9

  have FR9 : poly (TG7+TR9) z ∈ W8 z := mem_add M8_36 MR9

  have M9_0 : poly TOne z ∈ W9 z := old_mem M8_0

  have M9_1 : poly TX z ∈ W9 z := old_mem M8_1

  have M9_2 : poly TG1 z ∈ W9 z := old_mem M8_2

  have M9_4 : poly TG2 z ∈ W9 z := old_mem M8_4

  have M9_8 : poly TG3 z ∈ W9 z := old_mem M8_8

  have M9_9 : poly TG4 z ∈ W9 z := old_mem M8_9

  have M9_18 : poly TG5 z ∈ W9 z := old_mem M8_18

  have M9_17 : poly TG6 z ∈ W9 z := old_mem M8_17

  have M9_36 : poly TG7 z ∈ W9 z := old_mem M8_36

  have M9_35 : poly TG8 z ∈ W9 z := old_mem M8_35

  have M9_72 : poly TG9 z ∈ W9 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W8 z) (poly TRaw9 z)

  have mo : poly output z ∈ W9 z := by
    unfold output
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W9 z)) (mem_weighted ((122, some 62) : Key 72) M9_1)) (mem_weighted ((100, some 63) : Key 72) M9_2)) (mem_weighted ((126, some 64) : Key 72) M9_4)) (mem_weighted ((76, some 65) : Key 72) M9_8)) (mem_weighted ((24, some 66) : Key 72) M9_9)) (mem_weighted ((110, some 67) : Key 72) M9_18)) (mem_weighted ((22, some 68) : Key 72) M9_17)) (mem_weighted ((42, some 69) : Key 72) M9_36)) (mem_weighted ((18, some 70) : Key 72) M9_35)) (mem_weighted ((2, some 71) : Key 72) M9_72)) (mem_weighted ((0, some 72) : Key 72) M9_0)

  exact ⟨Capped.gate FL1 FR1 ((capTRaw1 z).trans (by decide : 2≤72)) (Capped.gate FL2 FR2 ((capTRaw2 z).trans (by decide : 4≤72)) (Capped.gate FL3 FR3 ((capTRaw3 z).trans (by decide : 8≤72)) (Capped.gate FL4 FR4 ((capTRaw4 z).trans (by decide : 9≤72)) (Capped.gate FL5 FR5 ((capTRaw5 z).trans (by decide : 18≤72)) (Capped.gate FL6 FR6 ((capTRaw6 z).trans (by decide : 18≤72)) (Capped.gate FL7 FR7 ((capTRaw7 z).trans (by decide : 36≤72)) (Capped.gate FL8 FR8 ((capTRaw8 z).trans (by decide : 36≤72)) (Capped.gate FL9 FR9 ((capTRaw9 z).trans (by decide : 72≤72)) (Capped.finish mo))))))))),Capped.gate FL5 FR5 ((capTRaw5 z).trans (by decide : 18≤72)) (Capped.gate FL6 FR6 ((capTRaw6 z).trans (by decide : 18≤72)) (Capped.gate FL7 FR7 ((capTRaw7 z).trans (by decide : 36≤72)) (Capped.gate FL8 FR8 ((capTRaw8 z).trans (by decide : 36≤72)) (Capped.gate FL9 FR9 ((capTRaw9 z).trans (by decide : 72≤72)) (Capped.finish mo)))))⟩

theorem actual_prefix_dependence (z z':Z) (hz : ∀ i : Fin 73, i.val<6 → z i=z' i) : W4 z=W4 z' := by

  have he0 : z 0=z' 0 := hz _ (by decide)

  have he1 : z 1=z' 1 := hz _ (by decide)

  have he2 : z 2=z' 2 := hz _ (by decide)

  have he3 : z 3=z' 3 := hz _ (by decide)

  have he4 : z 4=z' 4 := hz _ (by decide)

  have he5 : z 5=z' 5 := hz _ (by decide)

  simp only [W0, TL1, TR1, TRaw1, TG1, W1, TL2, TR2, TRaw2, TG2, W2, TL3, TR3, TRaw3, TG3, W3, TL4, TR4, TRaw4, W4, TX, poly,Term.ev,entry,he0, he1, he2, he3, he4, he5]

#print axioms actual

#print axioms actual_prefix_dependence

end

end MF25.PrefixFreedom.Witness9
