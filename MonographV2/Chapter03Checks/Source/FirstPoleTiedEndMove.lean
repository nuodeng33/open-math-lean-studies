import FirstPoleTiedSubring
import FirstPoleTiedAxisTerms

/-! The coefficient of the only c-term in row four is a unit at 31. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem norm3240 (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31] :
    V (3240:K)=1 := by
  let A := V.valuationSubring
  let n : A := (3240:ℕ)
  have unit : residue A n≠0 := by
    change residue A ((3240:ℕ):A)≠0
    rw [map_natCast]
    intro e
    have hp : (31:ResidueField A)=0 := CharP.cast_eq_zero _ 31
    apply one_ne_zero (α:=ResidueField A)
    push_cast at e
    linear_combination 2*e-209*hp
  have v : V (n:K)=1 := by
    refine le_antisymm n.property (le_of_not_gt fun h => unit ?_)
    exact (residue_eq_zero_iff n).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr h)
  change V (A.subtype ((3240:ℕ):A))=1 at v
  rw [map_natCast] at v
  exact v

#print axioms norm3240
end
end MultiplicationBudget.BReflection.Balanced.Blowup
