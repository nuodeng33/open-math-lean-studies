import SecondPoleLinkJetUnit
import SecondPoleLinkJetHighActual
import SecondPoleLinkConstantCompare
import SecondPoleLinkJetLayer
import SecondFiniteActualConstantProjection

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000

local instance secondPoleJetDataLiftTriple (R : Type) [CommRing R] : CommRing (DualNumber (DualNumber (DualNumber R))) :=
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


/-- A genuine first-order equation in the residue field for every
low/high pair. Both scales A and p are evaluated in the original DVR.
The pole inverse need only be divisible by p. -/
theorem second_actual_pair_rows (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (p : PencilSource) (hp : secondV q p≤1)
    (hx : secondV q secondOriginalEvenRow.x≤secondV q p)
    (hu : secondV q (secondOriginalEvenRow.u-2*secondOriginalEvenRow.t)≤secondV q p)
    (hc : secondV q secondOriginalEvenRow.c⁻¹≤secondV q p) :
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
      ∃ r : I, r.val=p ∧
        (∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
          ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (ρ (y j))))
            (pairedLine (finiteLowRowJet (ρ ∘ u)) (finiteBiScalar (ρ r)) (finiteBiScalar (ρ x))
              (finiteBiScalar (ρ d))) (finiteBiScalar (ρ r*ρ h))).coeff (finiteLowDegree i))=0) ∧
        (secondV q p<1 → ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
          ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (frozen ρ (y j))))
            (pairedLine (finiteLowRowJet (frozen ρ ∘ u)) ε (m x) (m d))
            (ε*m h)).coeff (finiteLowDegree i))=0) := by
  let z := secondOriginalEvenRow
  let l := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let v := secondV q
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι : I →+* PencilSource := I.toSubring.subtype
  let ρ := IsLocalRing.residue I
  let φ := finiteDualScaleMap (eval₂RingHom ι A) B
  let w := secondDividedRow p
  have hA0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hB0 := (_root_.map_ne_zero v).mp (zero_lt_one.trans_le F.big).ne'
  have hcp := zero_lt_one.trans D.hc
  have hc0 : z.c≠0 := (_root_.map_ne_zero v).mp hcp.ne'
  have hc' : 0<v z.c⁻¹ := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr (inv_ne_zero hc0))
  have hpp := hc'.trans_le hc
  have hp0 : p≠0 := (_root_.map_ne_zero v).mp hpp.ne'
  have bound (s a : PencilSource) (hs : v (z.c*s)≤v a) : v (s/p)≤v a := by
    rw [map_mul] at hs
    rw [map_div₀,div_le_iff₀ hpp,mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc zero_le)
    rw [map_inv₀,inv_mul_eq_div,le_div_iff₀ hcp,mul_comm]
    exact hs
  let A' : I := ⟨A,F.small.le⟩
  let p' : I := ⟨p,hp⟩
  let x : I := ⟨z.x/p,by change v (z.x/p)≤1;rw [map_div₀];exact (div_le_one₀ hpp).mpr hx⟩
  let d : I := ⟨(z.u-2*z.t)/p,by
    change v ((z.u-2*z.t)/p)≤1
    rw [map_div₀];exact (div_le_one₀ hpp).mpr hu⟩
  let h : I := ⟨z.c⁻¹/p,by change v (z.c⁻¹/p)≤1;rw [map_div₀];exact (div_le_one₀ hpp).mpr hc⟩
  have small (x : I) (h : v x.val<1) : ρ x=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (v.mem_maximalIdeal_iff.mpr h)
  have ha' : A'≠0 := fun h => hA0 (congrArg Subtype.val h)
  have hp' : p'≠0 := fun h => hp0 (congrArg Subtype.val h)
  have H := secondFinite_target_grade q A B F.small.le F.param F.big
  have ly (j : Fin 31) : ∃ y : I, φ (finiteScaleMonomial j.val y)=
      secondDualTargetLabels secondOriginalTargetLabels j := by
    have hj := H j.val
    rw [second_dual_ground] at hj
    exact finiteScaleMonomial_lift v A B hA0 hB0 j.val _ hj
  obtain ⟨ha,hb,hd,hf,hg,_,ht,_⟩ := second_original_colors
  have lu (j : Fin 10) : ∃ y : I, φ (finiteScaleMonomial (finiteLowFieldColor j) y)=
      finiteLowFieldValues w 0 j := by
    apply finiteScaleMonomial_lift v A B hA0 hB0
    fin_cases j
    · exact ⟨ha,F.a⟩
    · exact ⟨hb,F.b⟩
    · exact ⟨hd,D.hd⟩
    · exact ⟨hf,F.f⟩
    · exact ⟨hg,F.g⟩
    · exact ⟨ht,D.ht⟩
    · exact (secondFiniteValGrade v (v A) (v B) F.small.le).zero 0
    · exact ⟨rfl,bound z.s A D.hs⟩
    · exact ⟨rfl,bound l.r B D.hr⟩
    exact (secondFiniteValGrade v (v A) (v B) F.small.le).zero 3
  choose y hy using ly
  choose u hu' using lu
  have hY : Centered Y 32 := by
    rw [show Y=secondOriginalDualTarget from rfl,←secondOriginalDual_target_eq]
    exact AffineB.F_top _
  have hm : (NormalB.target (fun j => finiteScaleMonomial j.val (y j))).map φ=Y := by
    unfold Y secondOriginalDualTarget
    rw [NormalB.target_map]
    congr 1
    exact funext hy
  refine ⟨y,u,x,d,h,hy,hu',rfl,rfl,rfl,p',rfl,?_,?_⟩
  · intro i
    exact paired_ordinary_zero ι (Subring.subtype_injective _) ρ A' p' B ha' hB0
      (small A' F.small) x d h Y w y u hm hu' _ (second_actual_paired p hp0 hc0 i)
  intro hsmall i
  have hj : 4<finiteLowDegree i ∨ finiteLowDegree i=3 := by fin_cases i <;> decide
  exact paired_jet_zero ι (Subring.subtype_injective _) ρ A' p' B ha' hp' hB0
    (small A' F.small) (small p' hsmall) x d h Y w y u hY hm hu' _ hj (second_actual_paired p hp0 hc0 i)

#print axioms second_actual_pair_rows




end
end MultiplicationBudget.BReflection.Semilinear
