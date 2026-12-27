import FiniteCenterSource
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
attribute [local instance] Polynomial.algebra

theorem finiteCenterFraction :
    letI := finiteCenterAlg
    IsFractionRing FiniteCenterRing PencilSource := by
  letI := finiteCenterAlg
  letI : FaithfulSMul FiniteCenterRing PencilSource :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 finiteCenterToField_injective
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A:=PolySource) z
  exact ⟨sourceToDVR a,sourceToDVR b,by
    change z=finiteCenterToField (sourceToDVR a)/finiteCenterToField (sourceToDVR b)
    rw [finiteCenterToField_poly,finiteCenterToField_poly,←h]⟩

def finiteCenterResidue : FiniteCenterRing→+*L 31 :=
  IsLocalization.lift (M:=(zeroPrime (L 31)).primeCompl) (g:=constantCoeff)
    (fun a=>isUnit_iff_ne_zero.mpr (by
      intro h
      apply a.property
      change a.val ∈ Ideal.span {(X:PencilBase)}
      rw [←Polynomial.ker_constantCoeff]
      exact h))
lemma finiteCenterResidue_map (a:PencilBase) :
    finiteCenterResidue (algebraMap PencilBase FiniteCenterRing a)=a.coeff 0 :=
  IsLocalization.lift_eq _ _
lemma finiteCenterResidue_poly (p:PolySource) :
    finiteCenterResidue (sourceToDVR p)=algebraMap P31 (L 31) (p.eval 0) := by
  change finiteCenterResidue (algebraMap PencilBase FiniteCenterRing (algebraMap PolySource PencilBase p))=_
  rw [finiteCenterResidue_map]
  change (p.map (algebraMap P31 (L 31))).coeff 0 = _
  rw [coeff_map,coeff_zero_eq_eval_zero]
lemma finiteCenterResidue_surjective : Function.Surjective finiteCenterResidue := by
  intro r
  exact ⟨algebraMap PencilBase FiniteCenterRing (C r),by rw [finiteCenterResidue_map,coeff_C_zero]⟩
lemma finiteCenterResidue_ker :
    RingHom.ker finiteCenterResidue=IsLocalRing.maximalIdeal FiniteCenterRing :=
  IsLocalRing.ker_eq_maximalIdeal finiteCenterResidue finiteCenterResidue_surjective

def finiteCenterResidueEquiv : IsLocalRing.ResidueField FiniteCenterRing ≃+*L 31 :=
  (Ideal.quotEquivOfEq finiteCenterResidue_ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective finiteCenterResidue_surjective)
lemma finiteCenterResidueEquiv_map (x:FiniteCenterRing) :
    finiteCenterResidueEquiv (IsLocalRing.residue FiniteCenterRing x)=finiteCenterResidue x := rfl

def specialFieldEmbedding (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    L 31→+*L 31 :=
  IsFractionRing.lift (g:=(algebraMap P31 (L 31)).comp (familySpecial f))
    ((IsFractionRing.injective P31 (L 31)).comp hs)
lemma specialFieldEmbedding_poly (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) (a:P31) :
    specialFieldEmbedding f hs (algebraMap P31 (L 31) a)=algebraMap P31 (L 31) (familySpecial f a) :=
  IsFractionRing.lift_algebraMap _ _

theorem finiteCenter_special (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f)) :
    finiteCenterResidue.comp (finiteCenterBaseMap f hs)=
      (specialFieldEmbedding f hs).comp (constantCoeff : PencilBase→+*L 31) := by
  apply IsLocalization.ringHom_ext (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource))
  apply RingHom.ext
  intro p
  change finiteCenterResidue (finiteCenterBaseMap f hs (algebraMap PolySource PencilBase p))=
    specialFieldEmbedding f hs ((algebraMap PolySource PencilBase p).coeff 0)
  rw [finiteCenterBaseMap_poly,finiteCenterResidue_poly]
  change _=specialFieldEmbedding f hs ((p.map (algebraMap P31 (L 31))).coeff 0)
  rw [coeff_map,coeff_zero_eq_eval_zero,specialFieldEmbedding_poly]
  exact congrArg (algebraMap P31 (L 31)) (DFunLike.congr_fun (polySub_special f) p)

#print axioms finiteCenterFraction
#print axioms finiteCenter_special
end
end MultiplicationBudget.BReflection.Semilinear
