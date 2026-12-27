import SecondPoleLinkJetCases
import SecondPoleLinkJetNeither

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

/-- Unscaled first five coordinates, read before the two low-direction
slots are divided. The normalization is that of the actual pencil. -/
theorem second_jet_priorities (q : SecondActualPrime) (A B p : PencilSource)
    (F : SecondConstantScale q A B)
    (y : Fin 31→SecondFiniteInteger q) (u : Fin 10→SecondFiniteInteger q)
    (hy : ∀ j : Fin 31, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu : ∀ j : Fin 10, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues (secondDividedRow p) 0 j) :
    let I := SecondFiniteInteger q
    let E := SecondFiniteResidue q
    letI : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ := IsLocalRing.residue I
    let v := secondV q
    ∀ x d : E,
      let z := biChartAssignment (ρ ∘ y) (ρ ∘ u) x d
      (v trueParam<v A → JetPriority (z 0) (z 2)) ∧
      (1<v B → JetPriority (z 1) (z 3)) ∧
      (v actualSecondShiftedA<v A → z 0=0) ∧ (v secondFiniteShiftedB<v B → z 1=0) := by
  let v := secondV q
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι : I →+* PencilSource := I.toSubring.subtype
  let ρ := IsLocalRing.residue I
  let α := u 0-algebraMap ℚ I (3/8)*y 30
  let β := u 1-algebraMap ℚ I (3/8)*y 29
  have hA0 := (_root_.map_ne_zero v).mp F.bounds.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.bounds.big).ne'
  have hA := congrArg TrivSqZeroExt.fst (hu 0)
  change (C (u 0)*X).eval₂ ι A=secondOriginalEvenRow.a at hA
  rw [eval₂_mul,eval₂_C,eval₂_X] at hA
  have hB := congrArg TrivSqZeroExt.snd (hu 1)
  change B*(C (u 1)).eval₂ ι A=secondOriginalOddRow.b at hB
  rw [eval₂_C] at hB
  have h30 := congrArg TrivSqZeroExt.fst (hy 30)
  change (C (y 30)*X).eval₂ ι A=secondOriginalTargetLabels 30 at h30
  rw [eval₂_mul,eval₂_C,eval₂_X] at h30
  have h29 := congrArg TrivSqZeroExt.snd (hy 29)
  change B*(C (y 29)).eval₂ ι A=secondOriginalTargetLabels 29 at h29
  rw [eval₂_C] at h29
  have hα : ι α=actualSecondShiftedA/A := by
    unfold α
    rw [map_sub,map_mul,map_algebra_rat]
    apply (eq_div_iff hA0).mpr
    unfold actualSecondShiftedA
    linear_combination hA-algebraMap ℚ PencilSource (3/8)*h30
  have hβ : ι β=secondFiniteShiftedB/B := by
    unfold β
    rw [map_sub,map_mul,map_algebra_rat]
    apply (eq_div_iff hB0).mpr
    unfold secondFiniteShiftedB
    linear_combination hB-algebraMap ℚ PencilSource (3/8)*h29
  have hf := congrArg TrivSqZeroExt.fst (hu 3)
  change (C (u 3)*X).eval₂ ι A=secondOriginalEvenRow.f at hf
  rw [eval₂_mul,eval₂_C,eval₂_X] at hf
  have hg := congrArg TrivSqZeroExt.snd (hu 4)
  change B*(C (u 4)).eval₂ ι A=secondOriginalOddRow.g at hg
  rw [eval₂_C,mul_comm] at hg
  have hz (a : I) (r s : PencilSource) (hs : s≠0) (he : ι a=r/s) (hm : v r<v s) :
      ρ a=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply v.mem_maximalIdeal_iff.mpr
    change v (ι a)<1
    rw [he,map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr hs))).mpr hm
  have hone (a : I) (r s : PencilSource) (hs : s≠0) (he : ι a=r/s) (hm : s=r) :
      ρ a=1 := by
    rw [←hm,div_self hs] at he
    rw [show a=1 from Subtype.ext he,map_one]
  dsimp only
  intro x d
  let z := biChartAssignment (ρ ∘ y) (ρ ∘ u) x d
  have h0 : z 0=ρ α := by
    unfold α
    rw [map_sub,map_mul,map_algebra_rat]
    rfl
  have h1 : z 1=ρ β := by
    unfold β
    rw [map_sub,map_mul,map_algebra_rat]
    rfl
  have za (h : v actualSecondShiftedA<v A) : z 0=0 := h0.trans (hz _ _ _ hA0 hα h)
  have zb (h : v secondFiniteShiftedB<v B) : z 1=0 := h1.trans (hz _ _ _ hB0 hβ h)
  refine ⟨?_,?_,za,zb⟩
  · intro h
    rcases F.pivotA h with ha|⟨ha,ha'⟩
    · exact Or.inl (h0.trans (hone _ _ _ hA0 hα ha))
    exact Or.inr ⟨za ha',hone (u 3) _ _ hA0 ((eq_div_iff hA0).mpr hf) ha⟩
  intro h
  rcases F.pivotB h with hb|⟨hb,hb'⟩
  · exact Or.inl (h1.trans (hone _ _ _ hB0 hβ hb))
  exact Or.inr ⟨zb hb',hone (u 4) _ _ hB0 ((eq_div_iff hB0).mpr hg) hb⟩

#print axioms second_jet_priorities

end
end MultiplicationBudget.BReflection.Semilinear

