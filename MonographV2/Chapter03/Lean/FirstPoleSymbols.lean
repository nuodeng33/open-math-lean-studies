import PencilActualMap
import ActualPencilDegree

/-! Recover the field embedding from its unscaled source coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

def physical (c : Level) := scale c trueParam trueNormalized

theorem physical_sign (c : Level) (j : Fin 31) :
    (fractionSign P31) (physical c j) = physical c j ∨
    (fractionSign P31) (physical c j) = -physical c j := by
  unfold physical scale
  rw [map_mul, trueNormalized_sign, map_pow, trueParam_sign]
  rcases Nat.mod_two_eq_zero_or_one (c j) with h | h
  · left
    rw [h, pow_zero, pow_zero]
  · right
    rw [h, pow_one, pow_one, mul_neg]

variable (Ω : Type) [Field Ω] [Algebra PencilField Ω]
    (f : Fin 31 → PolySource) (hf : Function.Injective (familyPolySub f))
local notation "Emb" => @AlgHom PencilField PencilSource Ω _ _ _ (pencilAlgebra f hf) _

def parameter := algebraMap PencilField Ω (algebraMap PencilBase PencilField X)
def constants (j : Fin 31) := algebraMap PencilField Ω
  (algebraMap PencilBase PencilField (C (vars 31 j)))

theorem parameter_ne : parameter Ω ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap PencilField Ω).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective PencilBase PencilField)).mpr X_ne_zero)

include f hf in
theorem on_base (σ : Emb) (r : PencilBase) :
    σ (baseEmbedding f hf r) = algebraMap PencilField Ω (algebraMap PencilBase PencilField r) := by
  let := pencilAlgebra f hf
  rw [←fieldEmbedding_poly]
  exact σ.commutes _

include f hf in
theorem on_parameter (σ : Emb) : σ trueParam = parameter Ω := by
  have h := on_base Ω f hf σ X
  rw [baseEmbedding_X] at h
  exact h

include f hf in
theorem on_constants (σ : Emb) (j : Fin 31) :
    σ (trueLabels f hf j) = constants Ω j := on_base Ω f hf σ _

include f hf in
theorem coordinates_injective (c : Level) :
    Function.Injective (fun σ : Emb => σ ∘ physical c) := by
  let := pencilAlgebra f hf
  intro σ τ he
  have hx : σ trueParam = τ trueParam := (on_parameter Ω f hf σ).trans (on_parameter Ω f hf τ).symm
  have hv (j : Fin 31) : σ (trueNormalized j) = τ (trueNormalized j) := by
    have h := congrFun he j
    simp only [Function.comp_apply,physical,scale,map_mul,map_pow,on_parameter Ω f hf] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (parameter_ne Ω)) h
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (nonZeroDivisors PolySource)
  apply Polynomial.ringHom_ext
  · intro p
    let S := (σ.toRingHom.comp (algebraMap PolySource PencilSource)).comp C
    let T := (τ.toRingHom.comp (algebraMap PolySource PencilSource)).comp C
    change S p = T p
    refine DFunLike.congr_fun (show S = T from ?_) p
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (Subsingleton.elim
        (((σ.toRingHom.comp (algebraMap PolySource PencilSource)).comp C).comp MvPolynomial.C)
        (((τ.toRingHom.comp (algebraMap PolySource PencilSource)).comp C).comp MvPolynomial.C)) r
    · exact hv
  exact hx

#print axioms physical_sign
#print axioms on_parameter
#print axioms on_constants
#print axioms coordinates_injective
end
end MultiplicationBudget.BReflection.GeometricMass
