import GenericPointLift
import Mathlib.RingTheory.Jacobson.Artinian
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open PresentedPoints
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

abbrev GenericAffine := AffineAlgebra genericTarget
abbrev GenericEleven := ElevenAlgebra genericTarget

/-- Every actual prime of the generic original fiber has a field quotient.
The coordinates in its fraction field are a true original fiber point,
so the finite original source field controls all of them. -/
theorem generic_prime_maximal (p:Ideal GenericAffine) [p.IsPrime] : p.IsMaximal := by
  let D:=GenericAffine ⧸ p
  let E:=FractionRing D
  let π : GenericAffine→ₐ[Base] D:=Ideal.Quotient.mkₐ Base p
  let f : D→ₐ[Base] E:=IsScalarTower.toAlgHom Base D E
  let xD : Fin 31→D := π ∘ PresentedPoints.gen (affineEquations genericTarget)
  let xE : Fin 31→E := f ∘ xD
  let v : Point (affineEquations genericTarget) E :=
    mapPoint (f.comp π) (affineEquations genericTarget) (universal (affineEquations genericTarget))
  have hx : AffineB.F xE=(target genericTarget:E[X]) := (affinePointEquiv genericTarget v).property
  obtain ⟨g,hg⟩:=genericPointLift xE hx
  let : Module.Finite Base Source := originalFunctionFinite
  have hxD (i:Fin 31) : IsIntegral Base (xD i) := by
    apply (isIntegral_algHom_iff f (IsFractionRing.injective D E)).mp
    change IsIntegral Base (xE i)
    rw [←hg i]
    exact (IsIntegral.of_finite Base (MF25.BGenericSquare.vars 31 i)).map g
  let C:=integralClosure Base D
  let xC : Fin 31→C := fun i=>⟨xD i,hxD i⟩
  have hC : C.val.comp (MvPolynomial.aeval xC)=MvPolynomial.aeval xD := by
    ext i
    simp [xC]
  have heval : MvPolynomial.aeval xD = π.comp (Ideal.Quotient.mkₐ Base (relIdeal (affineEquations genericTarget))) := by
    ext i
    simp [xD,PresentedPoints.gen,Function.comp_apply]
  have hInt : Algebra.IsIntegral Base D := ⟨fun d=>by
    obtain ⟨z,rfl⟩:=Ideal.Quotient.mkₐ_surjective Base p d
    obtain ⟨a,rfl⟩:=Ideal.Quotient.mkₐ_surjective Base (relIdeal (affineEquations genericTarget)) z
    have ha:=DFunLike.congr_fun hC a
    rw [heval] at ha
    have hh : IsIntegral Base ((MvPolynomial.aeval xC a).val) := (MvPolynomial.aeval xC a).property
    rw [show (MvPolynomial.aeval xC a).val=π (Ideal.Quotient.mkₐ Base (relIdeal (affineEquations genericTarget)) a) from ha] at hh
    exact hh⟩
  let _:=hInt
  exact Ideal.Quotient.maximal_of_isField p (isField_of_isIntegral_of_isField' (S:=D) (Field.toIsField Base))

/-- Actual original generic affine coordinate algebra is finite, rather
than merely having a finite set of geometric points. -/
theorem genericAffine_finite : Module.Finite Base GenericAffine := by
  apply (Module.finite_iff_krullDimLE_zero Base GenericAffine).2
  rw [Ring.krullDimLE_zero_iff]
  intro p hp
  let _:=hp
  exact generic_prime_maximal p

theorem genericEleven_finite : Module.Finite Base GenericEleven := by
  let _:=genericAffine_finite
  exact Module.Finite.of_surjective (originalQuotientIso genericTarget genericTarget_center).toLinearMap
    (originalQuotientIso genericTarget genericTarget_center).surjective

#print axioms generic_prime_maximal
#print axioms genericAffine_finite
#print axioms genericEleven_finite
end
end MultiplicationBudget.BCoordAlgebra
