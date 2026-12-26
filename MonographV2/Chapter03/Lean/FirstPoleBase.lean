import FirstPoleSymbols

/-! At a nonzero parameter the physical target is still generic: the
polynomial family specializes at one to the independent label family. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

def rat {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (i : R →+* S) : R →ₐ[ℚ] S :=
  { i with commutes' := fun r => DFunLike.congr_fun (Subsingleton.elim (i.comp (algebraMap ℚ R)) (algebraMap ℚ S)) r }

def targetPolynomials (d : Level) : Fin 31 → PencilBase :=
  fun j => C (vars 31 j) * X ^ (d j % 2)

theorem independent_polynomials (d : Level) :
    AlgebraicIndependent ℚ (targetPolynomials d) := by
  let e : PencilBase →ₐ[ℚ] L 31 := rat (evalRingHom 1)
  apply AlgebraicIndependent.of_comp e
  have h : e ∘ targetPolynomials d = vars 31 := by
    funext j
    change eval 1 (C (vars 31 j) * X ^ (d j % 2)) = vars 31 j
    rw [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  rw [h]
  exact labels_independent (MvPolynomial.X : Fin 31 → P 31)
    (MvPolynomial.algebraicIndependent_X _ ℚ)

variable (Ω : Type) [Field Ω] [Algebra PencilField Ω]
def target (d : Level) : Fin 31 → Ω := scale d (parameter Ω) (constants Ω)
def baseMap := (algebraMap PencilField Ω).comp (algebraMap PencilBase PencilField)

theorem base_injective : Function.Injective (baseMap Ω) :=
  (algebraMap PencilField Ω).injective.comp (IsFractionRing.injective PencilBase PencilField)

theorem target_eq (d : Level) : target Ω d = baseMap Ω ∘ targetPolynomials d := by
  funext j
  rw [Function.comp_apply,targetPolynomials,map_mul,map_pow]
  rfl

theorem target_independent [CharZero Ω] (d : Level) :
    AlgebraicIndependent ℚ (target Ω d) := by
  rw [target_eq]
  exact (independent_polynomials d).map' (f:=rat (baseMap Ω)) (base_injective Ω)

#print axioms independent_polynomials
#print axioms base_injective
#print axioms target_independent
end
end MultiplicationBudget.BReflection.GeometricMass
