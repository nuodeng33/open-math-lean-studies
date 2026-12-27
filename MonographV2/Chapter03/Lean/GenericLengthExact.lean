import GenericSourceUnits
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open OrderedB PresentedPoints MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def sourceLiftQ : Source→ₐ[ℚ] GenericAffine :=
  IsLocalization.liftAlgHom (M:=nonZeroDivisors (P 31)) (f:=sourcePolyMap)
    (fun a=>sourcePolyMap_unit a.val (mem_nonZeroDivisors_iff_ne_zero.mp a.property))

lemma sourceLift_poly (a:P 31) : sourceLiftQ (algebraMap (P 31) Source a)=sourcePolyMap a := by
  exact IsLocalization.lift_eq _ _

lemma sourceLift_var (i:Fin 31) :
    sourceLiftQ (vars 31 i)=PresentedPoints.gen (affineEquations genericTarget) i := by
  rw [vars,Function.comp_apply,sourceLift_poly]
  exact MvPolynomial.aeval_X _ _

lemma genericUniversalPoint :
    AffineB.substitute AffineB.φ (PresentedPoints.gen (affineEquations genericTarget))=
      algebraMap Base GenericAffine ∘ MF25.BGenericSquare.gen originalFpoly := by
  rw [AffineB.φ_eval,←AffineB.output_iff,←NormalB.target_map]
  exact (affinePointEquiv genericTarget (universal (affineEquations genericTarget))).property

lemma sourceLift_commutes :
    sourceLiftQ.comp (K originalFpoly).val = IsScalarTower.toAlgHom ℚ Base GenericAffine := by
  unfold Base K
  apply IntermediateField.adjoin_algHom_ext (K:=GenericAffine) ℚ
  rintro _ ⟨i,rfl⟩
  change sourceLiftQ (algebraMap (P 31) Source (originalFpoly i)) =
    algebraMap Base GenericAffine (MF25.BGenericSquare.gen originalFpoly i)
  rw [sourceLift_poly]
  exact congrFun genericUniversalPoint i

def sourceLiftBase : Source→ₐ[Base] GenericAffine :=
  {sourceLiftQ.toRingHom with commutes':=fun a=>DFunLike.congr_fun sourceLift_commutes a}

theorem sourceLiftBase_surjective : Function.Surjective sourceLiftBase := by
  intro z
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mkₐ_surjective Base (relIdeal (affineEquations genericTarget)) z
  refine ⟨MvPolynomial.aeval (vars 31) a,?_⟩
  have h : sourceLiftBase.comp (MvPolynomial.aeval (vars 31)) =
    Ideal.Quotient.mkₐ Base (relIdeal (affineEquations genericTarget)) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact sourceLift_var i
  exact DFunLike.congr_fun h a

/-- The actual generic affine coordinate quotient (not merely its set of
geometric points) is the original finite function field as a Base-algebra. -/
def genericAffineFieldIso : GenericAffine ≃ₐ[Base] Source :=
  (AlgEquiv.ofBijective sourceLiftBase ⟨sourceLiftBase.injective,sourceLiftBase_surjective⟩).symm

theorem genericAffine_length_eq_N : Module.length Base GenericAffine=OrderedB.N := by
  let _:=originalFunctionFinite
  rw [genericAffineFieldIso.toLinearEquiv.length_eq,Module.length_eq_finrank]
  exact congrArg (fun n:ℕ=>(n:ℕ∞)) originalF_degree_eq_N

theorem genericEleven_length_eq_N : Module.length Base GenericEleven=OrderedB.N :=
  (original_length_eq genericTarget genericTarget_center).symm.trans genericAffine_length_eq_N

#print axioms genericAffineFieldIso
#print axioms genericAffine_length_eq_N
#print axioms genericEleven_length_eq_N
end
end MultiplicationBudget.BCoordAlgebra
