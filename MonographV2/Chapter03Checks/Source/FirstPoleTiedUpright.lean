import FirstPoleTiedMainInput
import FirstPoleTiedAb10b
import FirstPoleTiedAb11

/-! After the three unit ideal tests the only possible pole is the last affine parameter. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 6800000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R : K}
    [CharP (ResidueField V.valuationSubring) 31]

theorem only_constant (unit : mainInput) (p : Frame V R 1 z) (a : z 0=1) :
    V (z 7)≤1 ∧ 1<V (z 8) := by
  let y := replaceOdd (ground V R) (picture V z)
  have h0 : y 0=1 := picture_one (by decide) (by decide) a
  have e := ordinary p
  cases hu : hasPole V (z 7) <;> cases hc : hasPole V (z 8)
  · rw [hu,hc] at e
    exact (reject_main unit y h0 e).elim
  · exact ⟨pole_false hu,pole_true hc⟩
  · rw [hu,hc] at e
    exact (reject_ab10 y h0 (pole_u hu) e).elim
  · rw [hu,hc] at e
    exact (reject_ab11 y h0 (pole_u hu) (pole_c hc) e).elim

#print axioms only_constant
end
end MultiplicationBudget.BReflection.Balanced.Central
