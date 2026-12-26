import ActualPencilBase
import Mathlib.Algebra.MvPolynomial.Equiv
open Polynomial
namespace MultiplicationBudget.BReflection.Semilinear
open MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def polyFamilyAlg (f:Fin 31→PolySource) : PolySource→ₐ[ℚ] PolySource :=
  { familyPolySub f with
    commutes' := fun r => by
      change familyPolySub f (C (algebraMap ℚ P31 r))=C (algebraMap ℚ P31 r)
      rw [polySub_C]
      exact (MvPolynomial.aeval f).commutes r }

def augEquiv : P 32 ≃ₐ[ℚ] PolySource := MvPolynomial.finSuccEquiv ℚ 31
def augMap (f:Fin 31→PolySource) : P 32→ₐ[ℚ] P 32 :=
  augEquiv.symm.toAlgHom.comp ((polyFamilyAlg f).comp augEquiv.toAlgHom)
def augFamily (f:Fin 31→PolySource) : Fin 32→P 32 :=
  augMap f ∘ MvPolynomial.X

lemma aeval_aug (f:Fin 31→PolySource) : MvPolynomial.aeval (augFamily f)=augMap f := by
  apply MvPolynomial.algHom_ext
  intro i
  exact MvPolynomial.aeval_X _ _

theorem aug_independent (f:Fin 31→PolySource) (hf:Function.Injective (familyPolySub f)) :
    AlgebraicIndependent ℚ (augFamily f) := by
  apply algebraicIndependent_iff_injective_aeval.2
  rw [aeval_aug]
  exact augEquiv.symm.injective.comp (hf.comp augEquiv.injective)

lemma aug_zero (f:Fin 31→PolySource) :
    augFamily f 0=augEquiv.symm X := by
  unfold augFamily augMap Function.comp
  change augEquiv.symm (familyPolySub f (augEquiv (MvPolynomial.X 0)))=_
  rw [show augEquiv (MvPolynomial.X 0)=X from MvPolynomial.finSuccEquiv_X_zero,polySub_X]
lemma aug_succ (f:Fin 31→PolySource) (i:Fin 31) :
    augFamily f i.succ=augEquiv.symm (f i) := by
  unfold augFamily augMap Function.comp
  change augEquiv.symm (familyPolySub f (augEquiv (MvPolynomial.X i.succ)))=_
  rw [show augEquiv (MvPolynomial.X i.succ)=C (MvPolynomial.X i) from MvPolynomial.finSuccEquiv_X_succ,polySub_C]
  exact congrArg augEquiv.symm (MvPolynomial.aeval_X _ _)

variable {E:Type} [Field E] [Algebra ℚ E]
def evalAugPoly (z:Fin 32→E) : PolySource→+*E :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval (fun i:Fin 31=>z i.succ)).toRingHom (z 0)

lemma evalAugPoly_commutes (z:Fin 32→E) :
    (evalAugPoly z).comp augEquiv.toRingHom=(MvPolynomial.aeval z).toRingHom := by
  let e : P 32→ₐ[ℚ] E :=
    { (evalAugPoly z).comp augEquiv.toRingHom with
      commutes' := fun r => by
        change evalAugPoly z (augEquiv (algebraMap ℚ (P 32) r))=algebraMap ℚ E r
        rw [augEquiv.commutes]
        change evalAugPoly z (C (algebraMap ℚ P31 r))=algebraMap ℚ E r
        unfold evalAugPoly
        change Polynomial.eval₂ _ _ (C _) = _
        rw [eval₂_C]
        exact (MvPolynomial.aeval _).commutes r }
  have he: e=MvPolynomial.aeval z := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · change evalAugPoly z (augEquiv (MvPolynomial.X 0))=_
      rw [show augEquiv (MvPolynomial.X 0)=X from MvPolynomial.finSuccEquiv_X_zero]
      simp [evalAugPoly]
    · change evalAugPoly z (augEquiv (MvPolynomial.X j.succ))=_
      rw [show augEquiv (MvPolynomial.X j.succ)=C (MvPolynomial.X j) from MvPolynomial.finSuccEquiv_X_succ]
      simp [evalAugPoly]
  exact congrArg AlgHom.toRingHom he

lemma aug_eval (z:Fin 32→E) (p:PolySource) :
    MvPolynomial.aeval z (augEquiv.symm p)=evalAugPoly z p := by
  have h := DFunLike.congr_fun (evalAugPoly_commutes z) (augEquiv.symm p)
  change evalAugPoly z (augEquiv (augEquiv.symm p))=MvPolynomial.aeval z (augEquiv.symm p) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

lemma augPoint_zero (f:Fin 31→PolySource) (z:Fin 32→E) :
    pointEval (augFamily f) z 0=z 0 := by
  unfold pointEval
  rw [aug_zero,aug_eval]
  simp [evalAugPoly]

lemma augPoint_succ (f:Fin 31→PolySource) (z:Fin 32→E) (i:Fin 31) :
    pointEval (augFamily f) z i.succ=evalAugPoly z (f i) := by
  unfold pointEval
  rw [aug_succ,aug_eval]

#print axioms aug_independent
#print axioms augPoint_zero
#print axioms augPoint_succ
end
end MultiplicationBudget.BReflection.Semilinear
