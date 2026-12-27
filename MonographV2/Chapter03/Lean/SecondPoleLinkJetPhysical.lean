import SecondPoleLinkJetDataHeads
import SecondPoleLinkJetHeadPark
import SecondPoleLinkJetHighActual
import SecondPoleLinkConstantSlots
import SecondPoleLinkJetLayer
import SecondFiniteActualConstantProjection

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 132000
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


theorem second_three_small (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (u' : Fin 10→SecondFiniteInteger q)
    (hu' : ∀ j : Fin 10, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u' j))=finiteLowFieldValues {secondOriginalDualRow with c:=0}
      (secondOriginalDualRow.x*hOf secondOriginalDualTarget
        (sectionT secondOriginalDualTarget {secondOriginalDualRow with x:=0})) j) :
    let ρ := IsLocalRing.residue (SecondFiniteInteger q)
    ρ (u' 7)=0 ∧ ρ (u' 8)=0 ∧ ρ (u' 9)=0 := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let w := secondOriginalDualRow
  let l := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let T := sectionT Y {w with x:=0}
  let e := w.x*hOf Y T
  let I := SecondFiniteInteger q
  let ι : I →+* PencilSource := I.toSubring.subtype
  let ρ := IsLocalRing.residue I
  have hp := zero_lt_one.trans_le F.big
  have hs := congrArg TrivSqZeroExt.fst (hu' 7)
  have hr := congrArg TrivSqZeroExt.snd (hu' 8)
  have he := congrArg TrivSqZeroExt.snd (hu' 9)
  change (C (u' 7)*X).eval₂ ι A=z.s at hs
  change B*(C (u' 8)).eval₂ ι A=l.r at hr
  change B*(C (u' 9)*X).eval₂ ι A=e.snd at he
  rw [eval₂_mul,eval₂_C,eval₂_X] at hs he
  rw [eval₂_C] at hr
  have hξ : z.x*secondFiniteActualH.snd=3*e.snd := by
    have h := congrArg TrivSqZeroExt.snd actual_second_mixed_top
    change 3*(hOf Y T).snd+0*(hOf Y T).fst=secondFiniteActualH.snd at h
    change w.x.fst*secondFiniteActualH.snd=3*(w.x.fst*(hOf Y T).snd+w.x.snd*(hOf Y T).fst)
    rw [show w.x.snd=0 from secondFiniteActualX_snd_zero,←h]
    ring
  have small (x : I) (h : v (ι x)<1) : ρ x=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (v.mem_maximalIdeal_iff.mpr h)
  have h₇ : ρ (u' 7)=0 := by
    apply small
    have h := D.hs
    rw [←hs,map_mul,map_mul] at h
    have h' := (mul_lt_mul_iff_right₀ (zero_lt_one.trans D.hc)).mp
      (h.trans_lt (lt_mul_of_one_lt_left F.pos D.hc))
    exact (mul_lt_mul_iff_left₀ F.pos).mp (h'.trans_eq (one_mul _).symm)
  have h₈ : ρ (u' 8)=0 := by
    apply small
    have h := D.hr
    rw [←hr,map_mul,map_mul] at h
    have h' := (mul_lt_mul_iff_right₀ (zero_lt_one.trans D.hc)).mp
      (h.trans_lt (lt_mul_of_one_lt_left hp D.hc))
    exact (mul_lt_mul_iff_right₀ hp).mp (h'.trans_eq (mul_one _).symm)
  have h₉ : ρ (u' 9)=0 := by
    apply small
    have h := F.eta
    rw [hξ,←he,map_mul,show v 3=1 from secondAdic_nat_unit q 3 (by decide),one_mul,
      map_mul,map_mul,mul_left_comm,mul_comm (v B)] at h
    exact (mul_lt_mul_iff_left₀ (mul_pos F.pos hp)).mp (h.trans_eq (one_mul _).symm)
  exact ⟨h₇,h₈,h₉⟩

#print axioms second_three_small

set_option maxHeartbeats 270000 in
theorem second_physical_heads (q : SecondActualPrime) (A B : PencilSource)
    (F : SecondTopFrame q A B) (D : SecondConstantBounds q A B)
    (p : PencilSource) (y : Fin 31→SecondFiniteInteger q) (u : Fin 10→SecondFiniteInteger q)
    (hy : ∀ j : Fin 31, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial j.val (y j))=secondDualTargetLabels secondOriginalTargetLabels j)
    (hu : ∀ j : Fin 10, finiteDualScaleMap (eval₂RingHom (SecondFiniteInteger q).toSubring.subtype A) B
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues (secondDividedRow p) 0 j) :
    let I := SecondFiniteInteger q
    let E := SecondFiniteResidue q
    letI : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
    let ρ := IsLocalRing.residue I
    ∀ a b : E, ConstantHeads (constant_base (ρ ∘ y) (ρ ∘ u) a b) := by
  let v := secondV q
  let z := secondOriginalEvenRow
  let w := secondOriginalDualRow
  let l := secondOriginalOddRow
  let Y := secondOriginalDualTarget
  let T := sectionT Y {w with x:=0}
  let e := w.x*hOf Y T
  let I := SecondFiniteInteger q
  let E := SecondFiniteResidue q
  let _ : Algebra ℚ I := ((secondFiniteIntegralConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let _ : Algebra ℚ E := ((secondFiniteResidueConstants q).comp (algebraMap ℚ (L 31))).toAlgebra
  let ι : I →+* PencilSource := I.toSubring.subtype
  let ρ := IsLocalRing.residue I
  have hp := zero_lt_one.trans_le F.big
  have ha0 := (_root_.map_ne_zero v).mp F.pos.ne'
  have hb0 := (_root_.map_ne_zero v).mp hp.ne'
  have uniq := finite_scale_determined ι (Subring.subtype_injective _) A B ha0 hb0
  obtain ⟨y',u',hy',hu',hz⟩ := secondFinite_actual_constant_low_projection q A B ha0 hb0
    F.small F.param F.big F.a F.b D.hd F.f F.g F.s F.r D.ht D.hc
  have eq : y'=y := _root_.funext fun j => uniq j.val ((hy' j).trans (hy j).symm)
  subst y'
  have eq₀ (j : Fin 10) (hj : j.val<6) : u' j=u j := by
    exact uniq (finiteLowFieldColor j) ((hu' j).trans
      ((finite_head_prefix w e ⟨z.s/p,0⟩ ⟨0,l.r/p⟩ j hj).trans (hu j).symm))
  obtain ⟨h₇,h₈,h₉⟩ := second_three_small q A B F D u' hu'
  have transfer := @transfer_constant_heads E (inferInstanceAs (Field E))
    (inferInstanceAs (Algebra ℚ E))
  exact transfer (ρ ∘ y) (ρ ∘ u) (ρ ∘ u') h₇ h₈ h₉
    (fun j e=>congrArg ρ (eq₀ j e)) hz

#print axioms second_physical_heads




end
end MultiplicationBudget.BReflection.Semilinear
