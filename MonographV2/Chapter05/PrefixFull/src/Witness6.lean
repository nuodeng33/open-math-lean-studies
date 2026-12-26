import PrefixWordCore
open Polynomial Set Filter MF25.DoubleOrbit.Chart
open scoped Topology
namespace MF25.PrefixFreedom.Witness6
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
abbrev T := Term 33
abbrev Z := E 32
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

def TL2 : T := ((0 : T) + (entry ((11, some 0) : Key 32) * TX))

def TR2 : T := ((0 : T) + (entry ((114, some 1) : Key 32) * TX))

def TRaw2 : T := (TG1+TL2)*(TG1+TR2)

def TG2 : T := TRaw2

def W2 (z:Z) : Space ℝ := adjoin (W1 z) (poly TRaw2 z)

theorem capTL2 (z:Z) : (poly TL2 z).natDegree≤1 := by
  unfold TL2
  exact deg_add (zero_cap z 1) (deg_weighted ((11, some 0) : Key 32) ((capTX z).trans (by decide : 1≤1)))

theorem capTR2 (z:Z) : (poly TR2 z).natDegree≤1 := by
  unfold TR2
  exact deg_add (zero_cap z 1) (deg_weighted ((114, some 1) : Key 32) ((capTX z).trans (by decide : 1≤1)))

theorem capTRaw2 (z:Z) : (poly TRaw2 z).natDegree≤4 := by
  unfold TRaw2
  exact deg_mul (deg_add (capTG1 z) ((capTL2 z).trans (by decide : 1≤2))) (deg_add (capTG1 z) ((capTR2 z).trans (by decide : 1≤2)))

theorem capTG2 (z:Z) : (poly TG2 z).natDegree≤4 := capTRaw2 z

def TL3 : T := ((0 : T) + (entry ((85, some 2) : Key 32) * TX) + (entry ((57, some 3) : Key 32) * TG1))

def TR3 : T := ((0 : T) + (entry ((97, some 4) : Key 32) * TX) + (entry ((8, some 5) : Key 32) * TG1))

def TRaw3 : T := (TG2+TL3)*(TG2+TR3)

def TG3 : T := TRaw3

def W3 (z:Z) : Space ℝ := adjoin (W2 z) (poly TRaw3 z)

theorem capTL3 (z:Z) : (poly TL3 z).natDegree≤2 := by
  unfold TL3
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((85, some 2) : Key 32) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((57, some 3) : Key 32) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTR3 (z:Z) : (poly TR3 z).natDegree≤2 := by
  unfold TR3
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((97, some 4) : Key 32) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((8, some 5) : Key 32) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTRaw3 (z:Z) : (poly TRaw3 z).natDegree≤8 := by
  unfold TRaw3
  exact deg_mul (deg_add (capTG2 z) ((capTL3 z).trans (by decide : 2≤4))) (deg_add (capTG2 z) ((capTR3 z).trans (by decide : 2≤4)))

theorem capTG3 (z:Z) : (poly TG3 z).natDegree≤8 := capTRaw3 z

def TL4 : T := ((0 : T) + (entry ((4, some 6) : Key 32) * TX) + (entry ((28, some 7) : Key 32) * TG1) + (entry ((63, none) : Key 32) * TG2))

def TR4 : T := ((0 : T) + (entry ((1, some 8) : Key 32) * TX) + (entry ((114, none) : Key 32) * TG1))

def TRaw4 : T := (TG3+TL4)*(TG2+TR4)

def TG4 : T := TRaw4

def W4 (z:Z) : Space ℝ := adjoin (W3 z) (poly TRaw4 z)

theorem capTL4 (z:Z) : (poly TL4 z).natDegree≤4 := by
  unfold TL4
  exact deg_add (deg_add (deg_add (zero_cap z 4) (deg_weighted ((4, some 6) : Key 32) ((capTX z).trans (by decide : 1≤4)))) (deg_weighted ((28, some 7) : Key 32) ((capTG1 z).trans (by decide : 2≤4)))) (deg_weighted ((63, none) : Key 32) ((capTG2 z).trans (by decide : 4≤4)))

theorem capTR4 (z:Z) : (poly TR4 z).natDegree≤2 := by
  unfold TR4
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((1, some 8) : Key 32) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((114, none) : Key 32) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTRaw4 (z:Z) : (poly TRaw4 z).natDegree≤12 := by
  unfold TRaw4
  exact deg_mul (deg_add (capTG3 z) ((capTL4 z).trans (by decide : 4≤8))) (deg_add (capTG2 z) ((capTR4 z).trans (by decide : 2≤4)))

theorem capTG4 (z:Z) : (poly TG4 z).natDegree≤12 := capTRaw4 z

def TL5 : T := ((0 : T) + (entry ((83, some 9) : Key 32) * TX) + (entry ((31, some 10) : Key 32) * TG1) + (entry ((82, some 11) : Key 32) * TG2) + (entry ((25, some 12) : Key 32) * TG3))

def TR5 : T := ((0 : T) + (entry ((42, some 13) : Key 32) * TX) + (entry ((28, some 14) : Key 32) * TG1))

def TRaw5 : T := (TG4+TL5)*(TG2+TR5)

def TG5 : T := TRaw5

def W5 (z:Z) : Space ℝ := adjoin (W4 z) (poly TRaw5 z)

theorem capTL5 (z:Z) : (poly TL5 z).natDegree≤8 := by
  unfold TL5
  exact deg_add (deg_add (deg_add (deg_add (zero_cap z 8) (deg_weighted ((83, some 9) : Key 32) ((capTX z).trans (by decide : 1≤8)))) (deg_weighted ((31, some 10) : Key 32) ((capTG1 z).trans (by decide : 2≤8)))) (deg_weighted ((82, some 11) : Key 32) ((capTG2 z).trans (by decide : 4≤8)))) (deg_weighted ((25, some 12) : Key 32) ((capTG3 z).trans (by decide : 8≤8)))

theorem capTR5 (z:Z) : (poly TR5 z).natDegree≤2 := by
  unfold TR5
  exact deg_add (deg_add (zero_cap z 2) (deg_weighted ((42, some 13) : Key 32) ((capTX z).trans (by decide : 1≤2)))) (deg_weighted ((28, some 14) : Key 32) ((capTG1 z).trans (by decide : 2≤2)))

theorem capTRaw5 (z:Z) : (poly TRaw5 z).natDegree≤16 := by
  unfold TRaw5
  exact deg_mul (deg_add (capTG4 z) ((capTL5 z).trans (by decide : 8≤12))) (deg_add (capTG2 z) ((capTR5 z).trans (by decide : 2≤4)))

theorem capTG5 (z:Z) : (poly TG5 z).natDegree≤16 := capTRaw5 z

def TL6 : T := ((0 : T) + (entry ((13, some 15) : Key 32) * TX) + (entry ((81, some 16) : Key 32) * TG1) + (entry ((115, some 17) : Key 32) * TG2) + (entry ((26, some 18) : Key 32) * TG3) + (entry ((102, some 19) : Key 32) * TG4))

def TR6 : T := ((0 : T) + (entry ((42, some 20) : Key 32) * TX) + (entry ((59, some 21) : Key 32) * TG1) + (entry ((100, some 22) : Key 32) * TG2) + (entry ((11, some 23) : Key 32) * TG3) + (entry ((89, some 24) : Key 32) * TG4))

def TRaw6 : T := (TG5+TL6)*(TG5+TR6)

def TG6 : T := TRaw6

def W6 (z:Z) : Space ℝ := adjoin (W5 z) (poly TRaw6 z)

theorem capTL6 (z:Z) : (poly TL6 z).natDegree≤12 := by
  unfold TL6
  exact deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 12) (deg_weighted ((13, some 15) : Key 32) ((capTX z).trans (by decide : 1≤12)))) (deg_weighted ((81, some 16) : Key 32) ((capTG1 z).trans (by decide : 2≤12)))) (deg_weighted ((115, some 17) : Key 32) ((capTG2 z).trans (by decide : 4≤12)))) (deg_weighted ((26, some 18) : Key 32) ((capTG3 z).trans (by decide : 8≤12)))) (deg_weighted ((102, some 19) : Key 32) ((capTG4 z).trans (by decide : 12≤12)))

theorem capTR6 (z:Z) : (poly TR6 z).natDegree≤12 := by
  unfold TR6
  exact deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 12) (deg_weighted ((42, some 20) : Key 32) ((capTX z).trans (by decide : 1≤12)))) (deg_weighted ((59, some 21) : Key 32) ((capTG1 z).trans (by decide : 2≤12)))) (deg_weighted ((100, some 22) : Key 32) ((capTG2 z).trans (by decide : 4≤12)))) (deg_weighted ((11, some 23) : Key 32) ((capTG3 z).trans (by decide : 8≤12)))) (deg_weighted ((89, some 24) : Key 32) ((capTG4 z).trans (by decide : 12≤12)))

theorem capTRaw6 (z:Z) : (poly TRaw6 z).natDegree≤32 := by
  unfold TRaw6
  exact deg_mul (deg_add (capTG5 z) ((capTL6 z).trans (by decide : 12≤16))) (deg_add (capTG5 z) ((capTR6 z).trans (by decide : 12≤16)))

theorem capTG6 (z:Z) : (poly TG6 z).natDegree≤32 := capTRaw6 z

def output : T := ((0 : T) + (entry ((66, some 25) : Key 32) * TX) + (entry ((0, some 26) : Key 32) * TG1) + (entry ((33, some 27) : Key 32) * TG2) + (entry ((79, some 28) : Key 32) * TG3) + (entry ((113, some 29) : Key 32) * TG4) + (entry ((76, some 30) : Key 32) * TG5) + (entry ((118, some 31) : Key 32) * TG6) + (entry ((0, some 32) : Key 32) * TOne))

theorem output_cap (z:Z) : (poly output z).natDegree≤32 := by
  unfold output
  exact deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (deg_add (zero_cap z 32) (deg_weighted ((66, some 25) : Key 32) ((capTX z).trans (by decide : 1≤32)))) (deg_weighted ((0, some 26) : Key 32) ((capTG1 z).trans (by decide : 2≤32)))) (deg_weighted ((33, some 27) : Key 32) ((capTG2 z).trans (by decide : 4≤32)))) (deg_weighted ((79, some 28) : Key 32) ((capTG3 z).trans (by decide : 8≤32)))) (deg_weighted ((113, some 29) : Key 32) ((capTG4 z).trans (by decide : 12≤32)))) (deg_weighted ((76, some 30) : Key 32) ((capTG5 z).trans (by decide : 16≤32)))) (deg_weighted ((118, some 31) : Key 32) ((capTG6 z).trans (by decide : 32≤32)))) (deg_weighted ((0, some 32) : Key 32) ((capTOne z).trans (by decide : 0≤32)))

theorem actual (z:Z) : Capped 32 (inputs ℝ) 6 (poly output z) ∧ Capped 32 (W4 z) 2 (poly output z) := by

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
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 32) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 32) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 32) M2_1)) (mem_weighted ((57, some 3) : Key 32) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 32) M2_1)) (mem_weighted ((8, some 5) : Key 32) M2_2)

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
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((4, some 6) : Key 32) M3_1)) (mem_weighted ((28, some 7) : Key 32) M3_2)) (mem_weighted ((63, none) : Key 32) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((1, some 8) : Key 32) M3_1)) (mem_weighted ((114, none) : Key 32) M3_2)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_8 ML4

  have FR4 : poly (TG2+TR4) z ∈ W3 z := mem_add M3_4 MR4

  have M4_0 : poly TOne z ∈ W4 z := old_mem M3_0

  have M4_1 : poly TX z ∈ W4 z := old_mem M3_1

  have M4_2 : poly TG1 z ∈ W4 z := old_mem M3_2

  have M4_4 : poly TG2 z ∈ W4 z := old_mem M3_4

  have M4_8 : poly TG3 z ∈ W4 z := old_mem M3_8

  have M4_12 : poly TG4 z ∈ W4 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W3 z) (poly TRaw4 z)

  have ML5 : poly TL5 z ∈ W4 z := by
    unfold TL5
    exact mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W4 z)) (mem_weighted ((83, some 9) : Key 32) M4_1)) (mem_weighted ((31, some 10) : Key 32) M4_2)) (mem_weighted ((82, some 11) : Key 32) M4_4)) (mem_weighted ((25, some 12) : Key 32) M4_8)

  have MR5 : poly TR5 z ∈ W4 z := by
    unfold TR5
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W4 z)) (mem_weighted ((42, some 13) : Key 32) M4_1)) (mem_weighted ((28, some 14) : Key 32) M4_2)

  have FL5 : poly (TG4+TL5) z ∈ W4 z := mem_add M4_12 ML5

  have FR5 : poly (TG2+TR5) z ∈ W4 z := mem_add M4_4 MR5

  have M5_0 : poly TOne z ∈ W5 z := old_mem M4_0

  have M5_1 : poly TX z ∈ W5 z := old_mem M4_1

  have M5_2 : poly TG1 z ∈ W5 z := old_mem M4_2

  have M5_4 : poly TG2 z ∈ W5 z := old_mem M4_4

  have M5_8 : poly TG3 z ∈ W5 z := old_mem M4_8

  have M5_12 : poly TG4 z ∈ W5 z := old_mem M4_12

  have M5_16 : poly TG5 z ∈ W5 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W4 z) (poly TRaw5 z)

  have ML6 : poly TL6 z ∈ W5 z := by
    unfold TL6
    exact mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W5 z)) (mem_weighted ((13, some 15) : Key 32) M5_1)) (mem_weighted ((81, some 16) : Key 32) M5_2)) (mem_weighted ((115, some 17) : Key 32) M5_4)) (mem_weighted ((26, some 18) : Key 32) M5_8)) (mem_weighted ((102, some 19) : Key 32) M5_12)

  have MR6 : poly TR6 z ∈ W5 z := by
    unfold TR6
    exact mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W5 z)) (mem_weighted ((42, some 20) : Key 32) M5_1)) (mem_weighted ((59, some 21) : Key 32) M5_2)) (mem_weighted ((100, some 22) : Key 32) M5_4)) (mem_weighted ((11, some 23) : Key 32) M5_8)) (mem_weighted ((89, some 24) : Key 32) M5_12)

  have FL6 : poly (TG5+TL6) z ∈ W5 z := mem_add M5_16 ML6

  have FR6 : poly (TG5+TR6) z ∈ W5 z := mem_add M5_16 MR6

  have M6_0 : poly TOne z ∈ W6 z := old_mem M5_0

  have M6_1 : poly TX z ∈ W6 z := old_mem M5_1

  have M6_2 : poly TG1 z ∈ W6 z := old_mem M5_2

  have M6_4 : poly TG2 z ∈ W6 z := old_mem M5_4

  have M6_8 : poly TG3 z ∈ W6 z := old_mem M5_8

  have M6_12 : poly TG4 z ∈ W6 z := old_mem M5_12

  have M6_16 : poly TG5 z ∈ W6 z := old_mem M5_16

  have M6_32 : poly TG6 z ∈ W6 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W5 z) (poly TRaw6 z)

  have mo : poly output z ∈ W6 z := by
    unfold output
    exact mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W6 z)) (mem_weighted ((66, some 25) : Key 32) M6_1)) (mem_weighted ((0, some 26) : Key 32) M6_2)) (mem_weighted ((33, some 27) : Key 32) M6_4)) (mem_weighted ((79, some 28) : Key 32) M6_8)) (mem_weighted ((113, some 29) : Key 32) M6_12)) (mem_weighted ((76, some 30) : Key 32) M6_16)) (mem_weighted ((118, some 31) : Key 32) M6_32)) (mem_weighted ((0, some 32) : Key 32) M6_0)

  exact ⟨Capped.gate FL1 FR1 ((capTRaw1 z).trans (by decide : 2≤32)) (Capped.gate FL2 FR2 ((capTRaw2 z).trans (by decide : 4≤32)) (Capped.gate FL3 FR3 ((capTRaw3 z).trans (by decide : 8≤32)) (Capped.gate FL4 FR4 ((capTRaw4 z).trans (by decide : 12≤32)) (Capped.gate FL5 FR5 ((capTRaw5 z).trans (by decide : 16≤32)) (Capped.gate FL6 FR6 ((capTRaw6 z).trans (by decide : 32≤32)) (Capped.finish mo)))))),Capped.gate FL5 FR5 ((capTRaw5 z).trans (by decide : 16≤32)) (Capped.gate FL6 FR6 ((capTRaw6 z).trans (by decide : 32≤32)) (Capped.finish mo))⟩

theorem actual_prefix_dependence (z z':Z) (hz : ∀ i : Fin 33, i.val<9 → z i=z' i) : W4 z=W4 z' := by

  have he0 : z 0=z' 0 := hz _ (by decide)

  have he1 : z 1=z' 1 := hz _ (by decide)

  have he2 : z 2=z' 2 := hz _ (by decide)

  have he3 : z 3=z' 3 := hz _ (by decide)

  have he4 : z 4=z' 4 := hz _ (by decide)

  have he5 : z 5=z' 5 := hz _ (by decide)

  have he6 : z 6=z' 6 := hz _ (by decide)

  have he7 : z 7=z' 7 := hz _ (by decide)

  have he8 : z 8=z' 8 := hz _ (by decide)

  simp only [W0, TL1, TR1, TRaw1, TG1, W1, TL2, TR2, TRaw2, TG2, W2, TL3, TR3, TRaw3, TG3, W3, TL4, TR4, TRaw4, W4, TX, poly,Term.ev,entry,he0, he1, he2, he3, he4, he5, he6, he7, he8]

#print axioms actual

#print axioms actual_prefix_dependence

end

end MF25.PrefixFreedom.Witness6
