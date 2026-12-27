import SecondPoleLinkSourceRank

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


open MultiplicationBudget.BReflection.QuarterRank

def singleLabels (even : Bool) : Fin 7 → Fin 31 :=
  if even then ![24,28,30,26,22,20,18] else ![24,28,29,25,21,20,17]

theorem singleLabels_injective (even : Bool) : Function.Injective (singleLabels even) := by
  intro i j he
  have h : ∀ b i j, singleLabels b i=singleLabels b j → i=j := by decide +kernel
  exact h even i j he

theorem second_single_rank (q : SecondActualPrime) (even : Bool)
    (a d r : PencilSource)
    (ha : secondV q a≤1) (hd : secondV q d≤1) (hr : secondV q r≤1)
    (generate : ∀ K : IntermediateField ℚ (secondK q),
      let S := secondGenerated q K
      let y := secondTrueY ∘ singleLabels even
      a∈S → d∈S → r∈S → y 0∈S → y 1∈S → y 2∈S →
        y 3∈S ∧ y 4∈S ∧ y 5∈S ∧ y 6∈S) : False := by
  let ρ := takeResidue (primeToField (secondIdeal q))
  let y := secondY q ∘ singleLabels even
  let p : Fin 6 → secondK q := ![ρ a,ρ d,ρ r,y 0,y 1,y 2]
  let K := IntermediateField.adjoin ℚ (Set.range p)
  have h (i : Fin 6) : p i∈K := IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  have hz (i : Fin 7) : (secondTrueY ∘ singleLabels even) i∈secondGenerated q K ↔ y i∈K :=
    secondGenerated_label q K (singleLabels even i)
  obtain ⟨u,v,w,s⟩ := generate K
    ((secondGenerated_iff q K _).mpr ⟨ha,h 0⟩)
    ((secondGenerated_iff q K _).mpr ⟨hd,h 1⟩)
    ((secondGenerated_iff q K _).mpr ⟨hr,h 2⟩)
    ((hz 0).mpr (h 3)) ((hz 1).mpr (h 4)) ((hz 2).mpr (h 5))
  have hy (i : Fin 7) : y i∈K := by
    fin_cases i
    · exact h 3
    · exact h 4
    · exact h 5
    · exact (hz 3).mp u
    · exact (hz 4).mp v
    · exact (hz 5).mp w
    exact (hz 6).mp s
  obtain ⟨hY,_⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change AlgebraicIndependent ℚ (secondY q) at hY
  have bad := (readout_rank (hY.comp (singleLabels even) (singleLabels_injective even)) hy).trans
    (rank_range_le p)
  exact (by decide : ¬(7:ℕ∞)≤6) bad

#print axioms singleLabels
#print axioms singleLabels_injective
#print axioms second_single_rank


end
end MultiplicationBudget.BReflection.Semilinear

