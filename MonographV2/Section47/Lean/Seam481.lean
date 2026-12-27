import TwistedTarget481
import Ch4Geom.M054
import Ch4Geom.M042
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace MultiplicationBudget.DropUnion.Twisted481

def Crosses481 (x : Plane) : Prop :=
  ∃ (y : Plane) (φ ψ : OpenPartialHomeomorph Plane FlatLocal25)
    (S T : Set Plane) (A B : FlatLocal25 ≃L[ℝ] FlatLocal25),
    IsPreconnected S ∧ IsPreconnected T ∧ x ∈ S ∧ x ∈ T ∧ y ∈ S ∧ y ∈ T ∧
    S ⊆ φ.source ∧ T ⊆ ψ.source ∧
    (∀ z ∈ S, z.val ∈ BOrdinary) ∧ (∀ z ∈ T, z.val ∈ BOrdinary) ∧
    HasFDerivAt (ψ ∘ φ.symm) A.toContinuousLinearMap (φ x) ∧
    HasFDerivAt (ψ ∘ φ.symm) B.toContinuousLinearMap (φ y) ∧
    0 < LinearMap.det A.toLinearEquiv.toLinearMap ∧
    LinearMap.det B.toLinearEquiv.toLinearMap < 0

def SeamTarget481 : Prop :=
  ∃ x : Plane, JoinedIn bFullBridgeReturn x.val (bDivisorPhysicalArc 0) ∧ Crosses481 x

end MultiplicationBudget.DropUnion.Twisted481
