module

public import WitnessCodes.Main
public import Pools.Main
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
variable {Ω S : Type} [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

def chance (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count

theorem normalized : IsProbabilityMeasure (chance Ω) := by
  constructor
  have eq : (Set.univ : Set Ω) = (univ : Finset Ω) := coe_univ.symm
  rw [chance,smul_apply,eq,Measure.count_apply_finset,card_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)]

omit [Nonempty Ω] in
theorem probability (P : Ω → Prop) :
    (chance Ω).real {ω | P ω} = 𝔼 ω, bit (P ω) := by
  classical
  have eq : {ω | P ω} = ↑(univ.filter P) := by ext;simp
  rw [measureReal_def,chance,smul_apply,eq,Measure.count_apply_finset,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,Fintype.expect_eq_sum_div_card]
  have value (ω : Ω) : bit (P ω) = if P ω then 1 else 0 := by simp [bit]
  simp only [value,Finset.sum_boole,div_eq_inv_mul]

end
end MultiplicationBudget.TerminalTests
