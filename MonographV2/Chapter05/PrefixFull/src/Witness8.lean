import PrefixWordCore
open Polynomial Set Filter MF25.DoubleOrbit.Chart
open scoped Topology
namespace MF25.PrefixFreedom.Witness8
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
abbrev T := Term 57
abbrev Z := E 56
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

def TL2 : T := ((0 : T) + (entry ((11, some 0) : Key 56) * TX))

def TR2 : T := ((0 : T) + (entry ((114, some 1) : Key 56) * TX))

def TRaw2 : T := (TG1+TL2)*(TG1+TR2)

def TG2 : T := TRaw2

def W2 (z:Z) : Space ℝ := adjoin (W1 z) (poly TRaw2 z)

theorem capTL2 (z:Z) : (poly TL2 z).natDegree≤1 := by
  unfold TL2
  exact deg_add (zero_cap z 1) (deg_weighted ((11, some 0) : Key 56) ((capTX z).trans (by decide : 1≤1)))

theorem capTR2 (z:Z) : (poly TR2 z).natDegree≤1 := by
  unfold TR2
  exact deg_add (zero_cap z 1) (deg_weighted ((114, some 1) : Key 56) ((capTX z).trans (by decide : 1≤1)))

theorem capTRaw2 (z:Z) : (poly TRaw2 z).natDegree≤4 := by
  unfold TRaw2
  exact deg_mul (deg_add (capTG1 z) ((capTL2 z).trans (by decide : 1≤2))) (deg_add (capTG1 z) ((capTR2 z).trans (by decide : 1≤2)))

theorem capTG2 (z:Z) : (poly TG2 z).natDegree≤4 := capTRaw2 z

def TL3 : T := ((0 : T) + (entry ((85, some 2) : Key 56) * TX) + (entry ((57, some 3) : Key 56) * TG1))

def TR3 : T := ((0 : T) + (entry ((97, some 4) : Key 56) * TX))

def TRaw3 : T := (TG2+TL3)*(TG1+TR3)

def TG3 : T := TRaw3

def W3 (z:Z) : Space ℝ := adjoin (W2 z) (poly TRaw3 z)

theorem capTL3 (z:Z) : (poly TL3 z).natDegree≤2 := by
  unfold TL3
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((85, some 2) : Key 56) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((57, some 3) : Key 56) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTR3 (z:Z) : (poly TR3 z).natDegree≤1 := by
  unfold TR3
  exact deg_add (zero_cap z 1) (deg_weighted ((97, some 4) : Key 56) ((capTX z).trans (by decide : 1≤1)))

theorem capTRaw3 (z:Z) : (poly TRaw3 z).natDegree≤6 := by
  unfold TRaw3
  exact deg_mul (deg_add (capTG2 z) ((capTL3 z).trans (by decide : 2≤4))) (deg_add (capTG1 z) ((capTR3 z).trans (by decide : 1≤2)))

theorem capTG3 (z:Z) : (poly TG3 z).natDegree≤6 := capTRaw3 z

def TL4 : T := ((0 : T) + (entry ((8, none) : Key 56) * TX) + (entry ((4, none) : Key 56) * TG1) + (entry ((28, none) : Key 56) * TG2))

def TR4 : T := ((0 : T))

def TRaw4 : T := (TG3+TL4)*(TX+TR4)

def TG4 : T := TRaw4

def W4 (z:Z) : Space ℝ := adjoin (W3 z) (poly TRaw4 z)

theorem capTL4 (z:Z) : (poly TL4 z).natDegree≤4 := by
  unfold TL4
  exact deg_add (deg_add (deg_add (zero_cap z 4) (deg_weighted ((8, none) : Key 56) ((capTX z).trans (by decide : 1≤4)))) (deg_weighted ((4, none) : Key 56) ((capTG1 z).trans (by decide : 2≤4)))) (deg_weighted ((28, none) : Key 56) ((capTG2 z).trans (by decide : 4≤4)))

theorem capTR4 (z:Z) : (poly TR4 z).natDegree≤0 := by
  unfold TR4
  exact zero_cap z 0

theorem capTRaw4 (z:Z) : (poly TRaw4 z).natDegree≤7 := by
  unfold TRaw4
  exact deg_mul (deg_add (capTG3 z) ((capTL4 z).trans (by decide : 4≤6))) (deg_add (capTX z) ((capTR4 z).trans (by decide : 0≤1)))

theorem capTG4 (z:Z) : (poly TG4 z).natDegree≤7 := capTRaw4 z

def TL5 : T := ((0 : T) + (entry ((63, some 5) : Key 56) * TX) + (entry ((1, some 6) : Key 56) * TG1) + (entry ((114, some 7) : Key 56) * TG2) + (entry ((83, some 8) : Key 56) * TG3))

def TR5 : T := ((0 : T) + (entry ((31, some 9) : Key 56) * TX) + (entry ((82, some 10) : Key 56) * TG1) + (entry ((25, some 11) : Key 56) * TG2) + (entry ((42, some 12) : Key 56) * TG3))

def TRaw5 : T := (TG4+TL5)*(TG4+TR5)

def TG5 : T := TRaw5

def W5 (z:Z) : Space ℝ := adjoin (W4 z) (poly TRaw5 z)

theorem capTL5 (z:Z) : (poly TL5 z).natDegree≤6 := by
  unfold TL5
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 6) (deg_weighted ((63, some 5) : Key 56) ((capTX z).trans (by decide : 1≤6)))) (deg_weighted ((1, some 6) : Key 56) ((capTG1 z).trans (by decide : 2≤6)))) (deg_weighted ((114, some 7) : Key 56) ((capTG2 z).trans (by decide : 4≤6)))) (deg_weighted ((83, some 8) : Key 56) ((capTG3 z).trans (by decide : 6≤6)))

theorem capTR5 (z:Z) : (poly TR5 z).natDegree≤6 := by
  unfold TR5
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 6) (deg_weighted ((31, some 9) : Key 56) ((capTX z).trans (by decide : 1≤6)))) (deg_weighted ((82, some 10) : Key 56) ((capTG1 z).trans (by decide : 2≤6)))) (deg_weighted ((25, some 11) : Key 56) ((capTG2 z).trans (by decide : 4≤6)))) (deg_weighted ((42, some 12) : Key 56) ((capTG3 z).trans (by decide : 6≤6)))

theorem capTRaw5 (z:Z) : (poly TRaw5 z).natDegree≤14 := by
  unfold TRaw5
  exact deg_mul (deg_add (capTG4 z) ((capTL5 z).trans (by decide : 6≤7))) (deg_add (capTG4 z) ((capTR5 z).trans (by decide : 6≤7)))

theorem capTG5 (z:Z) : (poly TG5 z).natDegree≤14 := capTRaw5 z

def TL6 : T := ((0 : T) + (entry ((28, some 13) : Key 56) * TX) + (entry ((13, some 14) : Key 56) * TG1) + (entry ((81, some 15) : Key 56) * TG2) + (entry ((115, some 16) : Key 56) * TG3) + (entry ((26, some 17) : Key 56) * TG4))

def TR6 : T := ((0 : T) + (entry ((102, some 18) : Key 56) * TX) + (entry ((42, some 19) : Key 56) * TG1) + (entry ((59, some 20) : Key 56) * TG2) + (entry ((100, some 21) : Key 56) * TG3) + (entry ((11, some 22) : Key 56) * TG4))

def TRaw6 : T := (TG5+TL6)*(TG5+TR6)

def TG6 : T := TRaw6

def W6 (z:Z) : Space ℝ := adjoin (W5 z) (poly TRaw6 z)

theorem capTL6 (z:Z) : (poly TL6 z).natDegree≤7 := by
  unfold TL6
  exact deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 7) (deg_weighted ((28, some 13) : Key 56) ((capTX z).trans (by decide : 1≤7)))) (deg_weighted ((13, some 14) : Key 56) ((capTG1 z).trans (by decide : 2≤7)))) (deg_weighted ((81, some 15) : Key 56) ((capTG2 z).trans (by decide : 4≤7)))) (deg_weighted ((115, some 16) : Key 56) ((capTG3 z).trans (by decide : 6≤7)))) (deg_weighted ((26, some 17) : Key 56) ((capTG4 z).trans (by decide : 7≤7)))

theorem capTR6 (z:Z) : (poly TR6 z).natDegree≤7 := by
  unfold TR6
  exact deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 7) (deg_weighted ((102, some 18) : Key 56) ((capTX z).trans (by decide : 1≤7)))) (deg_weighted ((42, some 19) : Key 56) ((capTG1 z).trans (by decide : 2≤7)))) (deg_weighted ((59, some 20) : Key 56) ((capTG2 z).trans (by decide : 4≤7)))) (deg_weighted ((100, some 21) : Key 56) ((capTG3 z).trans (by decide : 6≤7)))) (deg_weighted ((11, some 22) : Key 56) ((capTG4 z).trans (by decide : 7≤7)))

theorem capTRaw6 (z:Z) : (poly TRaw6 z).natDegree≤28 := by
  unfold TRaw6
  exact deg_mul (deg_add (capTG5 z) ((capTL6 z).trans (by decide : 7≤14))) (deg_add (capTG5 z) ((capTR6 z).trans (by decide : 7≤14)))

theorem capTG6 (z:Z) : (poly TG6 z).natDegree≤28 := capTRaw6 z

def TL7 : T := ((0 : T) + (entry ((89, some 23) : Key 56) * TX) + (entry ((66, some 24) : Key 56) * TG1) + (entry ((0, some 25) : Key 56) * TG2) + (entry ((33, some 26) : Key 56) * TG3) + (entry ((79, some 27) : Key 56) * TG4))

def TR7 : T := ((0 : T) + (entry ((113, some 28) : Key 56) * TX) + (entry ((76, some 29) : Key 56) * TG1) + (entry ((118, some 30) : Key 56) * TG2) + (entry ((40, some 31) : Key 56) * TG3) + (entry ((54, some 32) : Key 56) * TG4))

def TRaw7 : T := (TG5+TL7)*(TG5+TR7)

def TG7 : T := TRaw7-TG6

def W7 (z:Z) : Space ℝ := adjoin (W6 z) (poly TRaw7 z)

theorem capTL7 (z:Z) : (poly TL7 z).natDegree≤7 := by
  unfold TL7
  exact deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 7) (deg_weighted ((89, some 23) : Key 56) ((capTX z).trans (by decide : 1≤7)))) (deg_weighted ((66, some 24) : Key 56) ((capTG1 z).trans (by decide : 2≤7)))) (deg_weighted ((0, some 25) : Key 56) ((capTG2 z).trans (by decide : 4≤7)))) (deg_weighted ((33, some 26) : Key 56) ((capTG3 z).trans (by decide : 6≤7)))) (deg_weighted ((79, some 27) : Key 56) ((capTG4 z).trans (by decide : 7≤7)))

theorem capTR7 (z:Z) : (poly TR7 z).natDegree≤7 := by
  unfold TR7
  exact deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 7) (deg_weighted ((113, some 28) : Key 56) ((capTX z).trans (by decide : 1≤7)))) (deg_weighted ((76, some 29) : Key 56) ((capTG1 z).trans (by decide : 2≤7)))) (deg_weighted ((118, some 30) : Key 56) ((capTG2 z).trans (by decide : 4≤7)))) (deg_weighted ((40, some 31) : Key 56) ((capTG3 z).trans (by decide : 6≤7)))) (deg_weighted ((54, some 32) : Key 56) ((capTG4 z).trans (by decide : 7≤7)))

theorem capTRaw7 (z:Z) : (poly TRaw7 z).natDegree≤28 := by
  unfold TRaw7
  exact deg_mul (deg_add (capTG5 z) ((capTL7 z).trans (by decide : 7≤14))) (deg_add (capTG5 z) ((capTR7 z).trans (by decide : 7≤14)))

theorem capTG7 (z:Z) : (poly TG7 z).natDegree≤21 := by
  change (poly ((TG5+TL7)*(TG5+TR7)-(TG5+TL6)*(TG5+TR6)) z).natDegree≤21
  exact deg_repeated TG5 TG5 TL7 TR7 TL6 TR6 z (capTG5 z) (capTG5 z) (capTL7 z) ((capTL6 z).trans (by decide : 7≤7)) (capTR7 z) ((capTR6 z).trans (by decide : 7≤7)) (by decide) (by decide) (by decide)

def TL8 : T := ((0 : T) + (entry ((52, some 33) : Key 56) * TX) + (entry ((0, some 34) : Key 56) * TG1) + (entry ((119, some 35) : Key 56) * TG2) + (entry ((19, some 36) : Key 56) * TG3) + (entry ((72, some 37) : Key 56) * TG4) + (entry ((84, some 38) : Key 56) * TG5) + (entry ((30, some 39) : Key 56) * TG7))

def TR8 : T := ((0 : T) + (entry ((61, some 40) : Key 56) * TX) + (entry ((37, some 41) : Key 56) * TG1) + (entry ((27, some 42) : Key 56) * TG2) + (entry ((13, some 43) : Key 56) * TG3) + (entry ((60, some 44) : Key 56) * TG4) + (entry ((95, some 45) : Key 56) * TG5) + (entry ((43, some 46) : Key 56) * TG7))

def TRaw8 : T := (TG6+TL8)*(TG6+TR8)

def TG8 : T := TRaw8

def W8 (z:Z) : Space ℝ := adjoin (W7 z) (poly TRaw8 z)

theorem capTL8 (z:Z) : (poly TL8 z).natDegree≤21 := by
  unfold TL8
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 21) (deg_weighted ((52, some 33) : Key 56) ((capTX z).trans (by decide : 1≤21)))) (deg_weighted ((0, some 34) : Key 56) ((capTG1 z).trans (by decide : 2≤21)))) (deg_weighted ((119, some 35) : Key 56) ((capTG2 z).trans (by decide : 4≤21)))) (deg_weighted ((19, some 36) : Key 56) ((capTG3 z).trans (by decide : 6≤21)))) (deg_weighted ((72, some 37) : Key 56) ((capTG4 z).trans (by decide : 7≤21)))) (deg_weighted ((84, some 38) : Key 56) ((capTG5 z).trans (by decide : 14≤21)))) (deg_weighted ((30, some 39) : Key 56) ((capTG7 z).trans (by decide : 21≤21)))

theorem capTR8 (z:Z) : (poly TR8 z).natDegree≤21 := by
  unfold TR8
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 21) (deg_weighted ((61, some 40) : Key 56) ((capTX z).trans (by decide : 1≤21)))) (deg_weighted ((37, some 41) : Key 56) ((capTG1 z).trans (by decide : 2≤21)))) (deg_weighted ((27, some 42) : Key 56) ((capTG2 z).trans (by decide : 4≤21)))) (deg_weighted ((13, some 43) : Key 56) ((capTG3 z).trans (by decide : 6≤21)))) (deg_weighted ((60, some 44) : Key 56) ((capTG4 z).trans (by decide : 7≤21)))) (deg_weighted ((95, some 45) : Key 56) ((capTG5 z).trans (by decide : 14≤21)))) (deg_weighted ((43, some 46) : Key 56) ((capTG7 z).trans (by decide : 21≤21)))

theorem capTRaw8 (z:Z) : (poly TRaw8 z).natDegree≤56 := by
  unfold TRaw8
  exact deg_mul (deg_add (capTG6 z) ((capTL8 z).trans (by decide : 21≤28))) (deg_add (capTG6 z) ((capTR8 z).trans (by decide : 21≤28)))

theorem capTG8 (z:Z) : (poly TG8 z).natDegree≤56 := capTRaw8 z

def output : T := ((0 : T) + (entry ((61, some 47) : Key 56) * TX) + (entry ((113, some 48) : Key 56) * TG1) + (entry ((43, some 49) : Key 56) * TG2) + (entry ((123, some 50) : Key 56) * TG3) + (entry ((105, some 51) : Key 56) * TG4) + (entry ((12, some 52) : Key 56) * TG5) + (entry ((36, some 53) : Key 56) * TG6) + (entry ((70, some 54) : Key 56) * TG7) + (entry ((125, some 55) : Key 56) * TG8) + (entry ((0, some 56) : Key 56) * TOne))

theorem output_cap (z:Z) : (poly output z).natDegree≤56 := by
  unfold output
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 56) (deg_weighted ((61, some 47) : Key 56) ((capTX z).trans (by decide : 1≤56)))) (deg_weighted ((113, some 48) : Key 56) ((capTG1 z).trans (by decide : 2≤56)))) (deg_weighted ((43, some 49) : Key 56) ((capTG2 z).trans (by decide : 4≤56)))) (deg_weighted ((123, some 50) : Key 56) ((capTG3 z).trans (by decide : 6≤56)))) (deg_weighted ((105, some 51) : Key 56) ((capTG4 z).trans (by decide : 7≤56)))) (deg_weighted ((12, some 52) : Key 56) ((capTG5 z).trans (by decide : 14≤56)))) (deg_weighted ((36, some 53) : Key 56) ((capTG6 z).trans (by decide : 28≤56)))) (deg_weighted ((70, some 54) : Key 56) ((capTG7 z).trans (by decide : 21≤56)))) (deg_weighted ((125, some 55) : Key 56) ((capTG8 z).trans (by decide : 56≤56)))) (deg_weighted ((0, some 56) : Key 56) ((capTOne z).trans (by decide : 0≤56)))

theorem actual (z:Z) : Capped 56 (inputs ℝ) 8 (poly output z) ∧ Capped 56 (W4 z) 4 (poly output z) := by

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
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 56) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 56) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 56) M2_1)) (mem_weighted ((57, some 3) : Key 56) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 56) M2_1)

  have FL3 : poly (TG2+TL3) z ∈ W2 z := mem_add M2_4 ML3

  have FR3 : poly (TG1+TR3) z ∈ W2 z := mem_add M2_2 MR3

  have M3_0 : poly TOne z ∈ W3 z := old_mem M2_0

  have M3_1 : poly TX z ∈ W3 z := old_mem M2_1

  have M3_2 : poly TG1 z ∈ W3 z := old_mem M2_2

  have M3_4 : poly TG2 z ∈ W3 z := old_mem M2_4

  have M3_6 : poly TG3 z ∈ W3 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W2 z) (poly TRaw3 z)

  have ML4 : poly TL4 z ∈ W3 z := by
    unfold TL4
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((8, none) : Key 56) M3_1)) (mem_weighted ((4, none) : Key 56) M3_2)) (mem_weighted ((28, none) : Key 56) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact zero_mem (z:=z) (V:=W3 z)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_6 ML4

  have FR4 : poly (TX+TR4) z ∈ W3 z := mem_add M3_1 MR4

  have M4_0 : poly TOne z ∈ W4 z := old_mem M3_0

  have M4_1 : poly TX z ∈ W4 z := old_mem M3_1

  have M4_2 : poly TG1 z ∈ W4 z := old_mem M3_2

  have M4_4 : poly TG2 z ∈ W4 z := old_mem M3_4

  have M4_6 : poly TG3 z ∈ W4 z := old_mem M3_6

  have M4_7 : poly TG4 z ∈ W4 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W3 z) (poly TRaw4 z)

  have ML5 : poly TL5 z ∈ W4 z := by
    unfold TL5
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W4 z)) (mem_weighted ((63, some 5) : Key 56) M4_1)) (mem_weighted ((1, some 6) : Key 56) M4_2)) (mem_weighted ((114, some 7) : Key 56) M4_4)) (mem_weighted ((83, some 8) : Key 56) M4_6)

  have MR5 : poly TR5 z ∈ W4 z := by
    unfold TR5
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W4 z)) (mem_weighted ((31, some 9) : Key 56) M4_1)) (mem_weighted ((82, some 10) : Key 56) M4_2)) (mem_weighted ((25, some 11) : Key 56) M4_4)) (mem_weighted ((42, some 12) : Key 56) M4_6)

  have FL5 : poly (TG4+TL5) z ∈ W4 z := mem_add M4_7 ML5

  have FR5 : poly (TG4+TR5) z ∈ W4 z := mem_add M4_7 MR5

  have M5_0 : poly TOne z ∈ W5 z := old_mem M4_0

  have M5_1 : poly TX z ∈ W5 z := old_mem M4_1

  have M5_2 : poly TG1 z ∈ W5 z := old_mem M4_2

  have M5_4 : poly TG2 z ∈ W5 z := old_mem M4_4

  have M5_6 : poly TG3 z ∈ W5 z := old_mem M4_6

  have M5_7 : poly TG4 z ∈ W5 z := old_mem M4_7

  have M5_14 : poly TG5 z ∈ W5 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W4 z) (poly TRaw5 z)

  have ML6 : poly TL6 z ∈ W5 z := by
    unfold TL6
    exact mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W5 z)) (mem_weighted ((28, some 13) : Key 56) M5_1)) (mem_weighted ((13, some 14) : Key 56) M5_2)) (mem_weighted ((81, some 15) : Key 56) M5_4)) (mem_weighted ((115, some 16) : Key 56) M5_6)) (mem_weighted ((26, some 17) : Key 56) M5_7)

  have MR6 : poly TR6 z ∈ W5 z := by
    unfold TR6
    exact mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W5 z)) (mem_weighted ((102, some 18) : Key 56) M5_1)) (mem_weighted ((42, some 19) : Key 56) M5_2)) (mem_weighted ((59, some 20) : Key 56) M5_4)) (mem_weighted ((100, some 21) : Key 56) M5_6)) (mem_weighted ((11, some 22) : Key 56) M5_7)

  have FL6 : poly (TG5+TL6) z ∈ W5 z := mem_add M5_14 ML6

  have FR6 : poly (TG5+TR6) z ∈ W5 z := mem_add M5_14 MR6

  have M6_0 : poly TOne z ∈ W6 z := old_mem M5_0

  have M6_1 : poly TX z ∈ W6 z := old_mem M5_1

  have M6_2 : poly TG1 z ∈ W6 z := old_mem M5_2

  have M6_4 : poly TG2 z ∈ W6 z := old_mem M5_4

  have M6_6 : poly TG3 z ∈ W6 z := old_mem M5_6

  have M6_7 : poly TG4 z ∈ W6 z := old_mem M5_7

  have M6_14 : poly TG5 z ∈ W6 z := old_mem M5_14

  have M6_28 : poly TG6 z ∈ W6 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W5 z) (poly TRaw6 z)

  have ML7 : poly TL7 z ∈ W6 z := by
    unfold TL7
    exact mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W6 z)) (mem_weighted ((89, some 23) : Key 56) M6_1)) (mem_weighted ((66, some 24) : Key 56) M6_2)) (mem_weighted ((0, some 25) : Key 56) M6_4)) (mem_weighted ((33, some 26) : Key 56) M6_6)) (mem_weighted ((79, some 27) : Key 56) M6_7)

  have MR7 : poly TR7 z ∈ W6 z := by
    unfold TR7
    exact mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W6 z)) (mem_weighted ((113, some 28) : Key 56) M6_1)) (mem_weighted ((76, some 29) : Key 56) M6_2)) (mem_weighted ((118, some 30) : Key 56) M6_4)) (mem_weighted ((40, some 31) : Key 56) M6_6)) (mem_weighted ((54, some 32) : Key 56) M6_7)

  have FL7 : poly (TG5+TL7) z ∈ W6 z := mem_add M6_14 ML7

  have FR7 : poly (TG5+TR7) z ∈ W6 z := mem_add M6_14 MR7

  have M7_0 : poly TOne z ∈ W7 z := old_mem M6_0

  have M7_1 : poly TX z ∈ W7 z := old_mem M6_1

  have M7_2 : poly TG1 z ∈ W7 z := old_mem M6_2

  have M7_4 : poly TG2 z ∈ W7 z := old_mem M6_4

  have M7_6 : poly TG3 z ∈ W7 z := old_mem M6_6

  have M7_7 : poly TG4 z ∈ W7 z := old_mem M6_7

  have M7_14 : poly TG5 z ∈ W7 z := old_mem M6_14

  have M7_28 : poly TG6 z ∈ W7 z := old_mem M6_28

  have M7_21 : poly TG7 z ∈ W7 z := by
    change poly (TRaw7-TG6) z ∈ W7 z
    rw [poly_sub']
    exact (W7 z).sub_mem (BudgetAsymptotics.Circuit.new_mem (W6 z) (poly TRaw7 z)) M7_28

  have ML8 : poly TL8 z ∈ W7 z := by
    unfold TL8
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W7 z)) (mem_weighted ((52, some 33) : Key 56) M7_1)) (mem_weighted ((0, some 34) : Key 56) M7_2)) (mem_weighted ((119, some 35) : Key 56) M7_4)) (mem_weighted ((19, some 36) : Key 56) M7_6)) (mem_weighted ((72, some 37) : Key 56) M7_7)) (mem_weighted ((84, some 38) : Key 56) M7_14)) (mem_weighted ((30, some 39) : Key 56) M7_21)

  have MR8 : poly TR8 z ∈ W7 z := by
    unfold TR8
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W7 z)) (mem_weighted ((61, some 40) : Key 56) M7_1)) (mem_weighted ((37, some 41) : Key 56) M7_2)) (mem_weighted ((27, some 42) : Key 56) M7_4)) (mem_weighted ((13, some 43) : Key 56) M7_6)) (mem_weighted ((60, some 44) : Key 56) M7_7)) (mem_weighted ((95, some 45) : Key 56) M7_14)) (mem_weighted ((43, some 46) : Key 56) M7_21)

  have FL8 : poly (TG6+TL8) z ∈ W7 z := mem_add M7_28 ML8

  have FR8 : poly (TG6+TR8) z ∈ W7 z := mem_add M7_28 MR8

  have M8_0 : poly TOne z ∈ W8 z := old_mem M7_0

  have M8_1 : poly TX z ∈ W8 z := old_mem M7_1

  have M8_2 : poly TG1 z ∈ W8 z := old_mem M7_2

  have M8_4 : poly TG2 z ∈ W8 z := old_mem M7_4

  have M8_6 : poly TG3 z ∈ W8 z := old_mem M7_6

  have M8_7 : poly TG4 z ∈ W8 z := old_mem M7_7

  have M8_14 : poly TG5 z ∈ W8 z := old_mem M7_14

  have M8_28 : poly TG6 z ∈ W8 z := old_mem M7_28

  have M8_21 : poly TG7 z ∈ W8 z := old_mem M7_21

  have M8_56 : poly TG8 z ∈ W8 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W7 z) (poly TRaw8 z)

  have mo : poly output z ∈ W8 z := by
    unfold output
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W8 z)) (mem_weighted ((61, some 47) : Key 56) M8_1)) (mem_weighted ((113, some 48) : Key 56) M8_2)) (mem_weighted ((43, some 49) : Key 56) M8_4)) (mem_weighted ((123, some 50) : Key 56) M8_6)) (mem_weighted ((105, some 51) : Key 56) M8_7)) (mem_weighted ((12, some 52) : Key 56) M8_14)) (mem_weighted ((36, some 53) : Key 56) M8_28)) (mem_weighted ((70, some 54) : Key 56) M8_21)) (mem_weighted ((125, some 55) : Key 56) M8_56)) (mem_weighted ((0, some 56) : Key 56) M8_0)

  exact ⟨Capped.gate FL1 FR1 ((capTRaw1 z).trans (by decide : 2≤56)) (Capped.gate FL2 FR2 ((capTRaw2 z).trans (by decide : 4≤56)) (Capped.gate FL3 FR3 ((capTRaw3 z).trans (by decide : 6≤56)) (Capped.gate FL4 FR4 ((capTRaw4 z).trans (by decide : 7≤56)) (Capped.gate FL5 FR5 ((capTRaw5 z).trans (by decide : 14≤56)) (Capped.gate FL6 FR6 ((capTRaw6 z).trans (by decide : 28≤56)) (Capped.gate FL7 FR7 ((capTRaw7 z).trans (by decide : 28≤56)) (Capped.gate FL8 FR8 ((capTRaw8 z).trans (by decide : 56≤56)) (Capped.finish mo)))))))),Capped.gate FL5 FR5 ((capTRaw5 z).trans (by decide : 14≤56)) (Capped.gate FL6 FR6 ((capTRaw6 z).trans (by decide : 28≤56)) (Capped.gate FL7 FR7 ((capTRaw7 z).trans (by decide : 28≤56)) (Capped.gate FL8 FR8 ((capTRaw8 z).trans (by decide : 56≤56)) (Capped.finish mo))))⟩

theorem actual_prefix_dependence (z z':Z) (hz : ∀ i : Fin 57, i.val<5 → z i=z' i) : W4 z=W4 z' := by

  have he0 : z 0=z' 0 := hz _ (by decide)

  have he1 : z 1=z' 1 := hz _ (by decide)

  have he2 : z 2=z' 2 := hz _ (by decide)

  have he3 : z 3=z' 3 := hz _ (by decide)

  have he4 : z 4=z' 4 := hz _ (by decide)

  simp only [W0, TL1, TR1, TRaw1, TG1, W1, TL2, TR2, TRaw2, TG2, W2, TL3, TR3, TRaw3, TG3, W3, TL4, TR4, TRaw4, W4, TX, poly,Term.ev,entry,he0, he1, he2, he3, he4]

#print axioms actual

#print axioms actual_prefix_dependence

end

end MF25.PrefixFreedom.Witness8
