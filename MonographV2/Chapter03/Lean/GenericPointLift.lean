import OriginalLocalLength
import BQuarterActualLink.OriginalDegree
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open OrderedB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

abbrev Base := K originalFpoly
abbrev Source := L 31
def genericTarget : Base[X] := NormalB.target (gen originalFpoly)
lemma genericTarget_center : Centered genericTarget 32 := NormalB.target_top _
theorem originalFunctionFinite : Module.Finite Base Source := target_finite _ originalF_independent

variable {E:Type} [Field E] [Algebra Base E] [Algebra ℚ E] [IsScalarTower ℚ Base E]

/-- Every genuine field-valued generic affine fiber point comes from a
homomorphism of the original finite function field, with the prescribed
target coefficient field map (not an arbitrary embedding). -/
theorem genericPointLift (x:Fin 31→E)
    (hx:AffineB.F x=(target genericTarget:E[X])) :
    ∃ g:Source→ₐ[Base] E, ∀ i, g (vars 31 i)=x i := by
  let y : Fin 31→E := algebraMap Base E ∘ gen originalFpoly
  have hy : AlgebraicIndependent ℚ y :=
    (gen_independent _ originalF_independent).map' (f:=IsScalarTower.toAlgHom ℚ Base E) (algebraMap Base E).injective
  have he : pointEval originalFpoly x=y := by
    change AffineB.substitute AffineB.φ x=y
    rw [AffineB.φ_eval,←AffineB.output_iff]
    rw [←NormalB.target_map]
    exact hx
  have hi : AlgebraicIndependent ℚ x := preimage_independent x originalFpoly (by
    change AlgebraicIndependent ℚ (pointEval originalFpoly x)
    rw [he]
    exact hy)
  have hT : targetMap originalFpoly originalF_independent y hy=IsScalarTower.toAlgHom ℚ Base E := by
    unfold Base K
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨i,rfl⟩
    exact targetMap_gen originalFpoly originalF_independent y hy i
  have hR := evalLift_restrict originalFpoly originalF_independent y hy x hi he
  rw [hT] at hR
  let g:Source→ₐ[Base] E :=
    { (evalLift x hi).toRingHom with commutes' := fun k=>DFunLike.congr_fun hR k }
  exact ⟨g,fun i=>evalLift_var x hi i⟩

#print axioms genericPointLift
end
end MultiplicationBudget.BCoordAlgebra
