import FirstPoleTiedAxisNormalized
import FirstPoleTiedPivotS
import FirstPoleTiedPivotR

/-! Both outcomes of the original nonsquare obstruction are excluded by the weighted equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem exclude_qxab (p : Chart V true true R S z)
    (x : z 5=1) (a : z 0=1) (b : z 1=1)
    (d : V (z 2)<1) (u : V (z 7)≤1) (t : V (z 6)<1) (c : V (z 8)<1) : False := by
  have eq := topEquations _ (top_system_zero a b p.eq)
  have bound := bounded_top p u c
  obtain ⟨hu,ar|as0⟩ := limited p x a b d u t c
  · obtain ⟨hf,hg,hs,hr⟩ := ar
    exact bxrProof V (topPoint R S z) bound x p.nonS p.t p.r d t c hu hf hg hs hr eq
  obtain ⟨hf,hg,hs,hr⟩ := as0
  exact bxsProof V (topPoint R S z) bound x p.nonS p.t p.r d t c hu hf hg hs hr eq

#print axioms exclude_qxab
end
end MultiplicationBudget.BReflection.Balanced.Blowup
