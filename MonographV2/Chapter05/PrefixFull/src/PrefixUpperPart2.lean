import PrefixUpperPart1
import Witness9Cert
import Witness10Cert
import Witness11Cert


/- exact pending component PrefixUpperWitness9.lean source SHA256 6b851c89dca9b3988b4f329934b1a4a30e6d7407da93c146e55778c5e38f17b1; only import declarations consolidated. -/
open Polynomial Set Filter Topology MF25.DoubleOrbit.Chart
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom.Witness9
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem actual_four_history (A : Set CutMat) (z : Z) : FamilyHistory A 72 4 (W4 z) := by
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


  have H0 : FamilyHistory A 72 0 (W0 z) := .start
  have H1 : FamilyHistory A 72 1 (W1 z) := .step H0 FL1 FR1 ((capTRaw1 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H2 : FamilyHistory A 72 2 (W2 z) := .step H1 FL2 FR2 ((capTRaw2 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H3 : FamilyHistory A 72 3 (W3 z) := .step H2 FL3 FR3 ((capTRaw3 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H4 : FamilyHistory A 72 4 (W4 z) := .step H3 FL4 FR4 ((capTRaw4 z).trans (by decide)) (fun he => (by omega : False).elim)
  exact H4

def actualBasisTerms : Fin 6 → T := ![TOne,TX,TRaw1,TRaw2,TRaw3,TRaw4]
theorem actual_basis_span (z : Z) : W4 z = spanPolys (fun j => poly (actualBasisTerms j) z) := by
  change prefixHull (poly TRaw1 z) (poly TRaw2 z) (poly TRaw3 z) (poly TRaw4 z) = _
  rw [prefixHull_span]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_basis_degree (z : Z) (j : Fin 6) : (poly (actualBasisTerms j) z).natDegree≤16 := by
  fin_cases j
  · exact (capTOne z).trans (by decide)
  · exact (capTX z).trans (by decide)
  · exact (capTRaw1 z).trans (by decide)
  · exact (capTRaw2 z).trans (by decide)
  · exact (capTRaw3 z).trans (by decide)
  · exact (capTRaw4 z).trans (by decide)

theorem actual_open_family : UpperFamily 9 72 6 := by
  exact upper_family_from_witness (h:=6) (k:=5) actualBasisTerms W4 (poly output)
    (by decide) actual_basis_span actual_basis_degree actual_prefix_dependence actual_four_history
    (fun z => (actual z).2) output_cap (certified_open Filter.univ_mem)
#print axioms actual_open_family
end
end MF25.PrefixFreedom.Witness9


/- exact pending component PrefixUpperWitness10.lean source SHA256 26c0e7be273852b7da7b9b92a8cf37a8f5c2ff60ad69d52abd08436b6f8933f9; only import declarations consolidated. -/
open Polynomial Set Filter Topology MF25.DoubleOrbit.Chart
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom.Witness10
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem actual_four_history (A : Set CutMat) (z : Z) : FamilyHistory A 88 4 (W4 z) := by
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
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 88) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 88) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 88) M2_1)) (mem_weighted ((57, some 3) : Key 88) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 88) M2_1)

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
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((8, none) : Key 88) M3_1)) (mem_weighted ((4, none) : Key 88) M3_2)) (mem_weighted ((28, none) : Key 88) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((63, some 5) : Key 88) M3_1)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_6 ML4

  have FR4 : poly (TG1+TR4) z ∈ W3 z := mem_add M3_2 MR4


  have H0 : FamilyHistory A 88 0 (W0 z) := .start
  have H1 : FamilyHistory A 88 1 (W1 z) := .step H0 FL1 FR1 ((capTRaw1 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H2 : FamilyHistory A 88 2 (W2 z) := .step H1 FL2 FR2 ((capTRaw2 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H3 : FamilyHistory A 88 3 (W3 z) := .step H2 FL3 FR3 ((capTRaw3 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H4 : FamilyHistory A 88 4 (W4 z) := .step H3 FL4 FR4 ((capTRaw4 z).trans (by decide)) (fun he => (by omega : False).elim)
  exact H4

def actualBasisTerms : Fin 6 → T := ![TOne,TX,TRaw1,TRaw2,TRaw3,TRaw4]
theorem actual_basis_span (z : Z) : W4 z = spanPolys (fun j => poly (actualBasisTerms j) z) := by
  change prefixHull (poly TRaw1 z) (poly TRaw2 z) (poly TRaw3 z) (poly TRaw4 z) = _
  rw [prefixHull_span]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_basis_degree (z : Z) (j : Fin 6) : (poly (actualBasisTerms j) z).natDegree≤16 := by
  fin_cases j
  · exact (capTOne z).trans (by decide)
  · exact (capTX z).trans (by decide)
  · exact (capTRaw1 z).trans (by decide)
  · exact (capTRaw2 z).trans (by decide)
  · exact (capTRaw3 z).trans (by decide)
  · exact (capTRaw4 z).trans (by decide)

theorem actual_open_family : UpperFamily 10 88 6 := by
  exact upper_family_from_witness (h:=6) (k:=6) actualBasisTerms W4 (poly output)
    (by decide) actual_basis_span actual_basis_degree actual_prefix_dependence actual_four_history
    (fun z => (actual z).2) output_cap (certified_open Filter.univ_mem)
#print axioms actual_open_family
end
end MF25.PrefixFreedom.Witness10


/- exact pending component PrefixUpperWitness11.lean source SHA256 737d228427d129c67d0852fbcf0ed45015a64bcd443f670efb4266ac1c4538a7; only import declarations consolidated. -/
open Polynomial Set Filter Topology MF25.DoubleOrbit.Chart
open MultiplicationBudget.DropUnion MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
namespace MF25.PrefixFreedom.Witness11
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
theorem actual_four_history (A : Set CutMat) (z : Z) : FamilyHistory A 108 4 (W4 z) := by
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
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((11, some 0) : Key 108) M1_1)

  have MR2 : poly TR2 z ∈ W1 z := by
    unfold TR2
    exact mem_add (zero_mem (z:=z) (V:=W1 z)) (mem_weighted ((114, some 1) : Key 108) M1_1)

  have FL2 : poly (TG1+TL2) z ∈ W1 z := mem_add M1_2 ML2

  have FR2 : poly (TG1+TR2) z ∈ W1 z := mem_add M1_2 MR2

  have M2_0 : poly TOne z ∈ W2 z := old_mem M1_0

  have M2_1 : poly TX z ∈ W2 z := old_mem M1_1

  have M2_2 : poly TG1 z ∈ W2 z := old_mem M1_2

  have M2_4 : poly TG2 z ∈ W2 z := by
    exact BudgetAsymptotics.Circuit.new_mem (W1 z) (poly TRaw2 z)

  have ML3 : poly TL3 z ∈ W2 z := by
    unfold TL3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((85, some 2) : Key 108) M2_1)) (mem_weighted ((57, some 3) : Key 108) M2_2)

  have MR3 : poly TR3 z ∈ W2 z := by
    unfold TR3
    exact mem_add (mem_add (zero_mem (z:=z) (V:=W2 z)) (mem_weighted ((97, some 4) : Key 108) M2_1)) (mem_weighted ((8, some 5) : Key 108) M2_2)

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
    exact mem_add (mem_add (mem_add (zero_mem (z:=z) (V:=W3 z)) (mem_weighted ((4, none) : Key 108) M3_1)) (mem_weighted ((28, none) : Key 108) M3_2)) (mem_weighted ((63, none) : Key 108) M3_4)

  have MR4 : poly TR4 z ∈ W3 z := by
    unfold TR4
    exact zero_mem (z:=z) (V:=W3 z)

  have FL4 : poly (TG3+TL4) z ∈ W3 z := mem_add M3_8 ML4

  have FR4 : poly (TX+TR4) z ∈ W3 z := mem_add M3_1 MR4


  have H0 : FamilyHistory A 108 0 (W0 z) := .start
  have H1 : FamilyHistory A 108 1 (W1 z) := .step H0 FL1 FR1 ((capTRaw1 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H2 : FamilyHistory A 108 2 (W2 z) := .step H1 FL2 FR2 ((capTRaw2 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H3 : FamilyHistory A 108 3 (W3 z) := .step H2 FL3 FR3 ((capTRaw3 z).trans (by decide)) (fun he => (by omega : False).elim)
  have H4 : FamilyHistory A 108 4 (W4 z) := .step H3 FL4 FR4 ((capTRaw4 z).trans (by decide)) (fun he => (by omega : False).elim)
  exact H4

def actualBasisTerms : Fin 6 → T := ![TOne,TX,TRaw1,TRaw2,TRaw3,TRaw4]
theorem actual_basis_span (z : Z) : W4 z = spanPolys (fun j => poly (actualBasisTerms j) z) := by
  change prefixHull (poly TRaw1 z) (poly TRaw2 z) (poly TRaw3 z) (poly TRaw4 z) = _
  rw [prefixHull_span]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_basis_degree (z : Z) (j : Fin 6) : (poly (actualBasisTerms j) z).natDegree≤16 := by
  fin_cases j
  · exact (capTOne z).trans (by decide)
  · exact (capTX z).trans (by decide)
  · exact (capTRaw1 z).trans (by decide)
  · exact (capTRaw2 z).trans (by decide)
  · exact (capTRaw3 z).trans (by decide)
  · exact (capTRaw4 z).trans (by decide)

theorem actual_open_family : UpperFamily 11 108 6 := by
  exact upper_family_from_witness (h:=6) (k:=7) actualBasisTerms W4 (poly output)
    (by decide) actual_basis_span actual_basis_degree actual_prefix_dependence actual_four_history
    (fun z => (actual z).2) output_cap (certified_open Filter.univ_mem)
#print axioms actual_open_family
end
end MF25.PrefixFreedom.Witness11


/- exact pending component PrefixUpperSix.lean source SHA256 009f168e83803e0c6dc36eda3e7ed93f5ca7f06cb49977f11957353ba14b8de8; only import declarations consolidated. -/
namespace MF25.PrefixFreedom

/-- The six actual upper witnesses of the published prefix-freedom table.
Each gives a semialgebraic family consisting only of genuine four-product
register spaces and a nonempty real open subset of the exact-degree outputs.
This does not assert density or full real coverage. -/
theorem six_actual_upper_families :
    UpperFamily 6 32 9 ∧ UpperFamily 7 44 9 ∧ UpperFamily 8 56 5 ∧
    UpperFamily 9 72 6 ∧ UpperFamily 10 88 6 ∧ UpperFamily 11 108 6 :=
  ⟨Witness6.actual_open_family,Witness7.actual_open_family,Witness8.actual_open_family,
   Witness9.actual_open_family,Witness10.actual_open_family,Witness11.actual_open_family⟩
#print axioms six_actual_upper_families
end MF25.PrefixFreedom

