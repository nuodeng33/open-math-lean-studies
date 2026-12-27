import GenericQuotientFinite
import Mathlib.RingTheory.Ideal.Nonunits
open Polynomial
namespace MultiplicationBudget.BCoordAlgebra
open OrderedB PresentedPoints MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def sourcePolyMap : P 31→ₐ[ℚ] GenericAffine :=
  MvPolynomial.aeval (PresentedPoints.gen (affineEquations genericTarget))

lemma genuineSourcePoint : AffineB.F (vars 31)=(target genericTarget:Source[X]) := by
  have h : pointEval originalFpoly (vars 31)=algebraMap Base Source ∘ MF25.BGenericSquare.gen originalFpoly := by
    funext i
    have hi := eval_under (AlgHom.id ℚ Source) (originalFpoly i)
    exact hi.symm
  change AffineB.substitute AffineB.φ (vars 31)=_ at h
  rw [AffineB.φ_eval,←AffineB.output_iff,←NormalB.target_map] at h
  exact h

def actualSourcePoint : Point (affineEquations genericTarget) Source :=
  (affinePointEquiv genericTarget).symm ⟨vars 31,genuineSourcePoint⟩

instance genericAffine_nontrivial : Nontrivial GenericAffine :=
  PresentedPoints.nontrivial_of_point actualSourcePoint

/-- Every nonzero source polynomial is a unit on the actual generic
fiber algebra. Otherwise it vanishes modulo a maximal ideal, contradicting
the genuine field-valued generic point lift and the injection of P into L. -/
theorem sourcePolyMap_unit (a:P 31) (ha:a≠0) : IsUnit (sourcePolyMap a) := by
  by_contra h
  obtain ⟨p,hp,hm⟩:=exists_max_ideal_of_mem_nonunits h
  let _:=hp
  let D:=GenericAffine ⧸ p
  let E:=FractionRing D
  let π : GenericAffine→ₐ[Base] D:=Ideal.Quotient.mkₐ Base p
  let f : D→ₐ[Base] E:=IsScalarTower.toAlgHom Base D E
  let v : Point (affineEquations genericTarget) E :=
    mapPoint (f.comp π) (affineEquations genericTarget) (universal (affineEquations genericTarget))
  obtain ⟨g,hg⟩ := genericPointLift v.val (affinePointEquiv genericTarget v).property
  have hcomp : (g.restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ (P 31) Source) =
    ((f.comp π).restrictScalars ℚ).comp sourcePolyMap := by
    ext i
    change g (vars 31 i)=f (π (MvPolynomial.aeval (PresentedPoints.gen (affineEquations genericTarget)) (MvPolynomial.X i)))
    rw [MvPolynomial.aeval_X]
    exact hg i
  have hzero : π (sourcePolyMap a)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hc:=DFunLike.congr_fun hcomp a
  change g (algebraMap (P 31) Source a)=f (π (sourcePolyMap a)) at hc
  rw [hzero,map_zero] at hc
  have hA : algebraMap (P 31) Source a=0 := g.injective (hc.trans (map_zero g).symm)
  exact ha ((IsFractionRing.injective (P 31) Source) (hA.trans (map_zero _).symm))

#print axioms sourcePolyMap_unit
end
end MultiplicationBudget.BCoordAlgebra
