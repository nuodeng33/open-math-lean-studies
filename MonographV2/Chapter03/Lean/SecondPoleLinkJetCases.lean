import SecondPoleLinkJetData
import SecondPoleLinkJetThird
import SecondFiniteActualLostLabels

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
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open MF25.ReflectionSixthPacket.RatJet

/-- The two chart inputs are read from the single actual pair.
The divided chart includes a unit x as well as x with small nonzero valuation. -/
theorem second_physical_jet_cases (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (A B : PencilSource) (C : SecondConstantScale q A B) :
    let I := SecondFiniteInteger q
    let E := SecondFiniteResidue q
    letI : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ := IsLocalRing.residue I
    let φ := finiteDualScaleMap (eval₂RingHom I.toSubring.subtype A) B
    let z := secondOriginalEvenRow
    ∃ (p : PencilSource) (y : Fin 31→I) (u : Fin 10→I) (a b : E),
      (∀ j : Fin 31, φ (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j) ∧
      (∀ j : Fin 10, φ (finiteScaleMonomial (finiteLowFieldColor j) (u j))=
        finiteLowFieldValues (secondDividedRow p) 0 j) ∧
      (JetFourth (biChartAssignment (ρ ∘ y) (ρ ∘ u) a b) ∨
        (secondV q z.c⁻¹<secondV q z.x ∧ JetThird (biChartAssignment (ρ ∘ y) (ρ ∘ u) a b))) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ρ := IsLocalRing.residue I
  have hx := (second_constant_bounded q hq ho A B C).1
  have ha := (_root_.map_ne_zero v).mp C.bounds.pos.ne'
  have hb := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le C.bounds.big).ne'
  rcases second_constant_paired q hq ho A B C hx with ⟨_,datum⟩|⟨hl,datum⟩
  · obtain ⟨y,u,x,d,h,hy,hu,_,_,_,heads,hd,_,r,_,_,rows⟩ := datum
    have hc : v z.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ C.lower.hc
    refine ⟨z.c⁻¹,y,u,ρ x,ρ d,hy,hu,Or.inl ?_⟩
    exact jet_fourth_result ρ y u x d h (hd rfl)
      (jet_heads_same _ _ _ _ _ _ (heads (ρ x) (ρ d))) (rows hc)
  obtain ⟨y,u,x,d,h,hy,hu,_,_,_,heads,_,hd,r,hr,ordinary,rows⟩ := datum
  obtain ⟨hx',hh,hs,ht⟩ := hd rfl hl
  obtain ⟨hH,hJ⟩ := second_constant_x_larger q A B C.bounds C.lower hl
  have hj := second_high_small_rows q A B z.x ha hb C.bounds.small y u hy hu hH hJ
  have head (a : E) : ConstantHeads (biChartAssignment (ρ ∘ y) (ρ ∘ u) a (ρ d)) :=
    jet_heads_same _ _ _ _ _ _ (heads a (ρ d))
  by_cases hsmall : v z.x<1
  · refine ⟨z.x,y,u,0,ρ d,hy,hu,Or.inr ⟨hl,?_⟩⟩
    apply jet_third_small _ _ _ hs ht (fun a => (hj a (ρ d)).1) (fun a => (hj a (ρ d)).2) (head 0)
    intro i
    have H := jet_tangent_residue ρ y u x d h (rows hsmall) i
    rwa [hx',hh] at H
  have hnr : ρ r≠0 := by
    intro he
    have h₀ := v.mem_maximalIdeal_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
    change v r.val<1 at h₀
    rw [hr] at h₀
    exact hsmall h₀
  refine ⟨z.x,y,u,ρ r,ρ d,hy,hu,Or.inr ⟨hl,?_⟩⟩
  apply jet_third_unit _ _ _ _ hnr hs ht (fun a => (hj a (ρ d)).1) (fun a => (hj a (ρ d)).2)
    (head (ρ r))
  intro i
  have H := ordinary i
  rw [hx',hh,mul_zero] at H
  exact H

#print axioms second_physical_jet_cases

end
end MultiplicationBudget.BReflection.Semilinear

