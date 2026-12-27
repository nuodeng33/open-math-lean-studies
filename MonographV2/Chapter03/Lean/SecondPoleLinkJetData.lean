import SecondPoleLinkJetDataLift
import SecondPoleLinkJetPhysical

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000

local instance secondPoleJetDataTriple (R : Type) [CommRing R] : CommRing (DualNumber (DualNumber (DualNumber R))) :=
  MultiplicationBudget.BReflection.Semilinear.SecondPole.dualStepRing (DualNumber (DualNumber R))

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


def SecondPairedData (q : SecondActualPrime) (A B p : PencilSource) : Prop :=
    let I := SecondFiniteInteger q
    let E := SecondFiniteResidue q
    letI : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    letI : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ := IsLocalRing.residue I
    let φ := finiteDualScaleMap (eval₂RingHom I.toSubring.subtype A) B
    let z := secondOriginalEvenRow
    let ε := epsilonLine ρ
    let m := fun t => finiteJetMonomial 0 (frozen ρ t)
    ∃ (y : Fin 31→I) (u : Fin 10→I) (x d h : I),
      (∀ j : Fin 31, φ (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j) ∧
      (∀ j : Fin 10, φ (finiteScaleMonomial (finiteLowFieldColor j) (u j))=
        finiteLowFieldValues (secondDividedRow p) 0 j) ∧
      x.val=z.x/p ∧ d.val=(z.u-2*z.t)/p ∧ h.val=z.c⁻¹/p ∧
      (∀ a b, ConstantHeads (constant_base (ρ ∘ y) (ρ ∘ u) a b)) ∧
      (p=z.c⁻¹ → ρ h=1) ∧
      (p=z.x → secondV q z.c⁻¹<secondV q p → ρ x=1 ∧ ρ h=0 ∧ ρ (u 7)=0 ∧ ρ (u 8)=0) ∧
      ∃ r : I, r.val=p ∧
        (∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
          ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (ρ (y j))))
            (pairedLine (finiteLowRowJet (ρ ∘ u)) (finiteBiScalar (ρ r)) (finiteBiScalar (ρ x))
              (finiteBiScalar (ρ d))) (finiteBiScalar (ρ r*ρ h))).coeff (finiteLowDegree i))=0) ∧
        (secondV q p<1 → ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
          ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (frozen ρ (y j))))
            (pairedLine (finiteLowRowJet (frozen ρ ∘ u)) ε (m x) (m d))
            (ε*m h)).coeff (finiteLowDegree i))=0)

theorem second_paired_data (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (p : PencilSource) (hp : secondV q p≤1)
    (hx : secondV q secondOriginalEvenRow.x≤secondV q p)
    (hu : secondV q (secondOriginalEvenRow.u-2*secondOriginalEvenRow.t)≤secondV q p)
    (hc : secondV q secondOriginalEvenRow.c⁻¹≤secondV q p) :
    SecondPairedData q A B p := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let l := secondOriginalOddRow
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι : I →+* PencilSource := I.toSubring.subtype
  let ρ := IsLocalRing.residue I
  obtain ⟨y,u,x,d,h,hy,hu',hx',hd',hh',rows⟩ := second_actual_pair_rows q A B F D p hp hx hu hc
  have hm := second_physical_heads q A B F D p y u hy hu'
  have hc' := zero_lt_one.trans D.hc
  have hi : 0<v z.c⁻¹ := by rw [map_inv₀];exact inv_pos.mpr hc'
  have pp := hi.trans_le hc
  have hp0 := (_root_.map_ne_zero v).mp pp.ne'
  have one (t : I) (ht : ι t=p/p) : ρ t=1 := by
    rw [div_self hp0] at ht
    have hh : t=1 := Subtype.ext ht
    rw [hh,map_one]
  have small (t : I) (ht : v (ι t)<1) : ρ t=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (v.mem_maximalIdeal_iff.mpr ht)
  refine ⟨y,u,x,d,h,hy,hu',hx',hd',hh',hm,?_,?_,rows⟩
  · intro he
    exact one h (hh'.trans (congrArg (fun a => a/p) he.symm))
  intro he hl
  have h₁ := congrArg TrivSqZeroExt.fst (hu' 7)
  have h₂ := congrArg TrivSqZeroExt.snd (hu' 8)
  change (C (u 7)*X).eval₂ ι A=z.s/p at h₁
  change B*(C (u 8)).eval₂ ι A=l.r/p at h₂
  rw [eval₂_mul,eval₂_C,eval₂_X] at h₁
  rw [eval₂_C] at h₂
  have hs (a s : PencilSource) (ha : 0<v a) (hh : v (z.c*s)≤v a) :
      v (s/p)<v a := by
    rw [map_mul] at hh
    rw [map_div₀,div_lt_iff₀ pp,mul_comm]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hl ha)
    rw [map_inv₀,inv_mul_eq_div,le_div_iff₀ hc',mul_comm]
    exact hh
  refine ⟨one x (hx'.trans (congrArg (fun a => a/p) he.symm)),small h ?_,small _ ?_,small _ ?_⟩
  · change v h.val<1
    rw [hh',map_div₀];exact (div_lt_one₀ pp).mpr hl
  · have hh := hs A z.s F.pos D.hs
    rw [←h₁,map_mul] at hh
    exact (mul_lt_mul_iff_left₀ F.pos).mp (hh.trans_eq (one_mul _).symm)
  have hB := zero_lt_one.trans_le F.big
  have hh := hs B l.r hB D.hr
  rw [←h₂,map_mul] at hh
  exact (mul_lt_mul_iff_right₀ hB).mp (hh.trans_eq (mul_one _).symm)

theorem second_constant_paired (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (A B : PencilSource) (C : SecondConstantScale q A B)
    (hx : secondV q secondOriginalEvenRow.x≤1) :
    let v := secondV q
    let z := secondOriginalEvenRow
    (v z.x≤v z.c⁻¹ ∧ SecondPairedData q A B z.c⁻¹) ∨
      (v z.c⁻¹<v z.x ∧ SecondPairedData q A B z.x) := by
  let z := secondOriginalEvenRow
  let v := secondV q
  have h := second_constant_difference_bound q hq ho A B C
  change v (z.u-2*z.t)≤max (v z.x) (v z.c⁻¹) at h
  rcases le_or_gt (v z.x) (v z.c⁻¹) with h'|h'
  · rw [max_eq_right h'] at h
    have hc : v z.c⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ C.lower.hc
    exact Or.inl ⟨h',second_paired_data q A B C.bounds C.lower z.c⁻¹ hc.le h' h le_rfl⟩
  rw [max_eq_left h'.le] at h
  exact Or.inr ⟨h',second_paired_data q A B C.bounds C.lower z.x hx le_rfl h h'.le⟩

#print axioms SecondPairedData
#print axioms second_paired_data
#print axioms second_constant_paired

end
end MultiplicationBudget.BReflection.Semilinear


