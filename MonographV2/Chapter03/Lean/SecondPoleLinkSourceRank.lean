import SecondPoleLinkSourceRing
import QuarterRankGeometry

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 1800000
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
open MultiplicationBudget.PencilTwist.Terminal SecondPole MultiplicationBudget.BReflection.QuarterRank

theorem second_source_label (S : Subring PencilSource) (ht : trueParam≠0)
    (hm : trueParam∈S) (j : Fin 31) :
    (sourceGrade S trueParam ht hm).pure j.val (secondOriginalDualTarget.coeff j.val) ↔
      secondTrueY j∈S := by
  rw [second_dual_ground]
  change sourceColor S trueParam j.val
    (secondDualTargetLabels secondOriginalTargetLabels j) ↔ secondTrueY j∈S
  have h : j.val%4=0 ∨ j.val%4=1 ∨ j.val%4=2 ∨ j.val%4=3 := by omega
  rcases h with h|h|h|h
  · have h₁ : j.val%2=0 := by omega
    have h₂ : dst₂ j%2=0 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)=0 ∧ secondOriginalTargetLabels j∈S) ↔ secondTrueY j∈S
    rw [and_iff_right rfl,secondOriginalTargetLabels,scale,h₂,pow_zero,mul_one]
  · have h₁ : j.val%2≠0 := by omega
    have h₂ : dst₂ j%2=0 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)=0 ∧ secondOriginalTargetLabels j∈S) ↔ secondTrueY j∈S
    rw [and_iff_right rfl,secondOriginalTargetLabels,scale,h₂,pow_zero,mul_one]
  · have h₁ : j.val%2=0 := by omega
    have h₂ : dst₂ j%2=1 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)=0 ∧ Marked S trueParam (secondOriginalTargetLabels j)) ↔ secondTrueY j∈S
    rw [and_iff_right rfl,Marked,secondOriginalTargetLabels,scale,h₂,pow_one,mul_div_cancel_right₀ _ ht]
  · have h₁ : j.val%2≠0 := by omega
    have h₂ : dst₂ j%2=1 := by unfold dst₂;omega
    simp only [sourceColor,h,secondDualTargetLabels,h₁]
    change ((0:PencilSource)=0 ∧ Marked S trueParam (secondOriginalTargetLabels j)) ↔ secondTrueY j∈S
    rw [and_iff_right rfl,Marked,secondOriginalTargetLabels,scale,h₂,pow_one,mul_div_cancel_right₀ _ ht]

def squareKnown (j : Fin 31) : Prop :=
  j=30 ∨ j=29 ∨ j=28 ∨ j=26 ∨ j=25 ∨ j=24 ∨ j=22 ∨ j=21 ∨ j=20 ∨ j=16

theorem second_source_rank (q : SecondActualPrime) (a b c d e : PencilSource)
    (ha : secondV q a≤1) (hb : secondV q b≤1) (hc : secondV q c≤1)
    (hd : secondV q d≤1) (he : secondV q e≤1)
    (derive : ∀ K : IntermediateField ℚ (secondK q),
      let S := secondGenerated q K
      a∈S → b∈S → c∈S → d∈S → e∈S →
      (∀ j : Fin 31, squareKnown j → secondTrueY j∈S) →
      ∀ j : Fin 31, 15≤j.val → secondTrueY j∈S) : False := by
  let ρ := takeResidue (primeToField (secondIdeal q))
  let y := secondY q
  let p : Fin 15 → secondK q :=
    ![ρ a,ρ b,ρ c,ρ d,ρ e,y 30,y 29,y 28,y 26,y 25,y 24,y 22,y 21,y 20,y 16]
  let K := IntermediateField.adjoin ℚ (Set.range p)
  have h (j : Fin 15) : p j∈K := IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  have hs (j : Fin 31) (hj : squareKnown j) : secondTrueY j∈secondGenerated q K := by
    rw [secondGenerated_label]
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h 5
    · exact h 6
    · exact h 7
    · exact h 8
    · exact h 9
    · exact h 10
    · exact h 11
    · exact h 12
    · exact h 13
    · exact h 14
  have hd' := derive K
    ((secondGenerated_iff q K _).mpr ⟨ha,h 0⟩)
    ((secondGenerated_iff q K _).mpr ⟨hb,h 1⟩)
    ((secondGenerated_iff q K _).mpr ⟨hc,h 2⟩)
    ((secondGenerated_iff q K _).mpr ⟨hd,h 3⟩)
    ((secondGenerated_iff q K _).mpr ⟨he,h 4⟩) hs
  let index : Fin 16 → Fin 31 := fun i => ⟨i.val+15,by omega⟩
  have hinj : Function.Injective index := by
    intro i j hij
    have h' := congrArg Fin.val hij
    change i.val+15=j.val+15 at h'
    exact Fin.ext (by omega)
  have hp (i : Fin 16) : (y ∘ index) i∈K := by
    exact (secondGenerated_label q K (index i)).mp (hd' (index i) (by change 15 ≤ i.val+15;omega))
  obtain ⟨hy,_⟩ := physicalLabels_degree (A:=C₂) (secondIdeal q)
  change AlgebraicIndependent ℚ y at hy
  have impossible := (readout_rank (hy.comp index hinj) hp).trans (rank_range_le p)
  exact (by decide : ¬(16:ℕ∞)≤15) impossible

#print axioms second_source_label
#print axioms squareKnown
#print axioms second_source_rank

end
end MultiplicationBudget.BReflection.Semilinear

