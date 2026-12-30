import KSFullIsogenous
import Mathlib.Geometry.Manifold.MFDeriv.Basic

namespace KSTorus
open KSClifford
open scoped Matrix Manifold ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

namespace Mark
variable (P : Mark N)

abbrev TV (x : T N) := TangentSpace 𝓘(ℂ,P.Space) x

def trivial (x : T N) : P.TV x ≃L[ℂ] P.Space := tangentSpaceCastModel 𝓘(ℂ,P.Space) x

def covector (x : T N) (a : N → ℝ) (u : P.TV x) : ℝ :=
  a ⬝ᵥ P.home.symm (P.trivial x u)

def quartic (x : T N) (q : Tensor ℝ N) (a b c d : P.TV x) :=
  P.four q (P.trivial x a) (P.trivial x b) (P.trivial x c) (P.trivial x d)

end Mark

namespace Isogeny
variable {P U : Mark N} {Z : Mat ℤ N} (h : Isogeny P U Z)

def tangentMap (x : T N) : P.TV x →L[ℂ] U.TV (induce Z x) :=
  (U.trivial _).symm.toContinuousLinearMap.comp
     ((P.linearLift U h.linear).comp (P.trivial x).toContinuousLinearMap)

theorem actualDerivative (x : T N) :
    HasMFDerivAt 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x (h.tangentMap x) := by
  refine ⟨(induceContinuous _).continuousAt,?_⟩
  exact (h.derivative x).hasFDerivWithinAt

include h in
theorem mfCoordinates (x : T N) (u : P.TV x) :
    U.trivial (induce Z x) (mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x u) =
     P.linearLift U h.linear (P.trivial x u) := by
  rw [(h.actualDerivative x).mfderiv]
  exact (U.trivial _).apply_symm_apply _

include h in
theorem pullbackOne (x : T N) (w : N → ℝ) (u : P.TV x) :
    U.covector (induce Z x) w (mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x u) =
      P.covector x (R (Q Z) *ᵥ w) u := by
  rw [Mark.covector,h.mfCoordinates]
  exact h.read _ _

include h in
theorem pullbackFour {q : Tensor ℝ N} {r : ℝ} (e : scales (R (Q Z)) r q)
    (x : T N) (a b c d : P.TV x) :
    let f := mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x
    U.quartic (induce Z x) q (f a) (f b) (f c) (f d) =
      r * P.quartic x q a b c d := by
  simp only [Mark.quartic,h.mfCoordinates]
  exact P.pullFour h e _ _ _ _

end Isogeny
end
end KSTorus
