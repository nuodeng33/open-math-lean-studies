import ActualPencilEmbedding
open Polynomial
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
open scoped nonZeroDivisors

attribute [local instance] Polynomial.algebra
abbrev PencilBase := (L 31)[X]
abbrev PencilField := FractionRing PencilBase
abbrev PencilSource := FractionRing PolySource

instance coefficientLocalization :
    IsLocalization ((nonZeroDivisors P31).map (C: P31→+*PolySource)) PencilBase :=
  Polynomial.isLocalization _ _

def polynomialEmbedding (f:Fin 31→PolySource) : PolySource→+*PencilSource :=
  (algebraMap PolySource PencilSource).comp (familyPolySub f)
lemma polynomialEmbedding_inj (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    Function.Injective (polynomialEmbedding f) :=
  (IsFractionRing.injective PolySource PencilSource).comp hf

def baseEmbedding (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    PencilBase→+*PencilSource :=
  IsLocalization.lift (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource)) (g:=polynomialEmbedding f)
    (fun a=>isUnit_iff_ne_zero.mpr (fun hz=>by
      have hzero : a.val=0 :=
        polynomialEmbedding_inj f hf (hz.trans (map_zero _).symm)
      have hmem:=a.property
      obtain ⟨r,hr,he⟩:=hmem
      have hr0:=mem_nonZeroDivisors_iff_ne_zero.mp hr
      change C r=a.val at he
      rw [hzero,map_eq_zero_iff _ C_injective] at he
      exact hr0 he))

lemma baseEmbedding_poly (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) (p:PolySource) :
    baseEmbedding f hf (algebraMap PolySource PencilBase p)=polynomialEmbedding f p :=
  IsLocalization.lift_eq _ _

lemma canonicalPoly_injective : Function.Injective (algebraMap PolySource PencilBase) :=
  Polynomial.map_injective _ (IsFractionRing.injective P31 (L 31))

theorem baseEmbedding_injective (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    Function.Injective (baseEmbedding f hf) := by
  apply (IsLocalization.lift_injective_iff _).2
  intro x y
  constructor
  · intro h
    rw [canonicalPoly_injective h]
  · intro h
    rw [polynomialEmbedding_inj f hf h]

def fieldEmbedding (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    PencilField→+*PencilSource :=
  IsFractionRing.lift (baseEmbedding_injective f hf)
lemma fieldEmbedding_poly (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) (a:PencilBase) :
    fieldEmbedding f hf (algebraMap PencilBase PencilField a)=baseEmbedding f hf a :=
  IsFractionRing.lift_algebraMap _ _

lemma baseEmbedding_X (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    baseEmbedding f hf X=algebraMap PolySource PencilSource X := by
  have h:=baseEmbedding_poly f hf (X:PolySource)
  change baseEmbedding f hf (Polynomial.map (algebraMap P31 (L 31)) X)=
    algebraMap PolySource PencilSource (familyPolySub f X) at h
  simpa only [map_X,polySub_X] using h

def polynomialSignAlg (R:Type) [CommRing R] : R[X]≃ₐ[R] R[X] :=
  AlgEquiv.ofCommutes (polynomialSign R) (fun _=>polynomialSign_C _)

lemma coeffSub_sign (f:Fin 31→PolySource) (hs:∀ i,polynomialSign P31 (f i)=f i) :
    (polynomialSign P31).toRingHom.comp (familyCoeffSub f)=familyCoeffSub f := by
  have h : ((polynomialSignAlg P31).toAlgHom.restrictScalars ℚ).comp (MvPolynomial.aeval f)=MvPolynomial.aeval f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact hs i
  exact congrArg AlgHom.toRingHom h

lemma polySub_sign (f:Fin 31→PolySource) (hs:∀ i,polynomialSign P31 (f i)=f i) :
    (polynomialSign P31).toRingHom.comp (familyPolySub f)=
      (familyPolySub f).comp (polynomialSign P31).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    change polynomialSign P31 (familyPolySub f (C a))=familyPolySub f (polynomialSign P31 (C a))
    rw [polynomialSign_C,polySub_C]
    exact DFunLike.congr_fun (coeffSub_sign f hs) a
  · change polynomialSign P31 (familyPolySub f X)=familyPolySub f (polynomialSign P31 X)
    rw [polySub_X,polynomialSign_X,map_neg,polySub_X]

lemma canonical_polySign (p:PolySource) :
    polynomialSign (L 31) (algebraMap PolySource PencilBase p)=
      algebraMap PolySource PencilBase (polynomialSign P31 p) := by
  change (p.map (algebraMap P31 (L 31))).comp (-X)=(p.comp (-X)).map (algebraMap P31 (L 31))
  rw [Polynomial.map_comp]
  simp

lemma base_commutes_poly (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f))
    (hs:∀ i,polynomialSign P31 (f i)=f i) (p:PolySource) :
    fractionSign P31 (baseEmbedding f hf (algebraMap PolySource PencilBase p)) =
      baseEmbedding f hf (polynomialSign (L 31) (algebraMap PolySource PencilBase p)) := by
  rw [baseEmbedding_poly,canonical_polySign,baseEmbedding_poly]
  change fractionSign P31 (algebraMap PolySource PencilSource (familyPolySub f p))=
    algebraMap PolySource PencilSource (familyPolySub f (polynomialSign P31 p))
  rw [fractionSign_poly]
  exact congrArg (algebraMap PolySource PencilSource) (DFunLike.congr_fun (polySub_sign f hs) p)

theorem actual_base_commutes (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f))
    (hs:∀ i,polynomialSign P31 (f i)=f i) :
    (fractionSign P31).toRingHom.comp (baseEmbedding f hf) =
      (baseEmbedding f hf).comp (polynomialSign (L 31)).toRingHom := by
  apply IsLocalization.ringHom_ext (M:=(nonZeroDivisors P31).map (C:P31→+*PolySource))
  exact RingHom.ext (base_commutes_poly f hf hs)

theorem actualFirst_base_commutes :
    (fractionSign P31).toRingHom.comp (baseEmbedding familyOne familyOne_injective) =
      (baseEmbedding familyOne familyOne_injective).comp (polynomialSign (L 31)).toRingHom :=
  actual_base_commutes _ _ (family₁_sign_fixed _)
theorem actualSecond_base_commutes :
    (fractionSign P31).toRingHom.comp (baseEmbedding familyTwo familyTwo_injective) =
      (baseEmbedding familyTwo familyTwo_injective).comp (polynomialSign (L 31)).toRingHom :=
  actual_base_commutes _ _ (family₂_sign_fixed _)

#print axioms baseEmbedding_injective
#print axioms actualFirst_base_commutes
#print axioms actualSecond_base_commutes
end
end MultiplicationBudget.BReflection.Semilinear
