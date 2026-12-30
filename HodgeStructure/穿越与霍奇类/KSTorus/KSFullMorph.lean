import KSFullLie
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace KSTorus
open KSClifford Topology Filter
open scoped Matrix Manifold ContDiff
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Mark
variable (P : Mark N)

def realModel : (N → ℝ) ≃ₗ[ℝ] P.Space where
  toEquiv := P.home.toEquiv
  map_add' := P.homeAdd
  map_smul' := by
    intro r x
    have e := P.homeAct x (r:ℂ)
    change P.home (r • x) = r • P.home x
    rw [← IsScalarTower.algebraMap_smul ℂ r (P.home x)]
    simp only [act,Complex.ofReal_re,Complex.ofReal_im,zero_smul,add_zero] at e
    exact e

theorem dimension : 2 * Module.finrank ℂ P.Space = Fintype.card N := by
  have h := Module.finrank_mul_finrank ℝ ℂ P.Space
  rw [Complex.finrank_real_complex,←P.realModel.finrank_eq,Module.finrank_pi] at h
  exact h

variable (U : Mark N)

theorem commutes {A : Mat ℝ N} (e : A*U.J = P.J*A) (x : N → ℝ) (z : ℂ) :
    Aᵀ *ᵥ P.act z x = U.act z (Aᵀ *ᵥ x) := by
  have k : Aᵀ * P.tangent = U.tangent * Aᵀ := by
    rw [tangent,tangent,←Matrix.transpose_mul,←Matrix.transpose_mul,←e]
  rw [act,act,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,k]

def linearLift {A : Mat ℝ N} (e : A*U.J = P.J*A) : P.Space →L[ℂ] U.Space where
  toFun z := U.home (Aᵀ *ᵥ P.home.symm z)
  map_add' x y := by rw [P.inverseAddition,Matrix.mulVec_add,U.homeAdd]
  map_smul' := by
    intro z x
    rw [P.inverseScale,P.commutes U e,U.homeAct,RingHom.id_apply]
  cont := by
    apply U.home.continuous.comp
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun k _ =>
       continuous_const.mul ((continuous_apply k).comp P.home.symm.continuous)

theorem analytic (f : T N →+ T N) (hc : Continuous f) (L : P.Space →L[ℂ] U.Space)
    (e : ∀ x, f (P.exp x) = U.exp (L x)) :
    ContMDiff 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) ω f := by
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨hc.continuousAt,?_⟩
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℂ ω (fun z => U.chart (f x) (f ((P.chart x).symm z))) (P.chart x x)
  rw [P.chartInverse]
  simp only [e]
  exact U.postAnalytic L.contDiff.contDiffAt (by rw [←e,P.expHere])

theorem induceLift {Z : Mat ℤ N} (e : R (Q Z) * U.J = P.J * R (Q Z)) (x : P.Space) :
    induce Z (P.exp x) = U.exp (P.linearLift U e x) := by
  change induce Z (proj (P.home.symm x)) =
    U.exp (U.home ((R (Q Z))ᵀ *ᵥ P.home.symm x))
  rw [coordinates,U.expHome]

theorem induceAnalytic {Z : Mat ℤ N} (e : R (Q Z) * U.J = P.J * R (Q Z)) :
    ContMDiff 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) ω (induce Z) :=
  P.analytic U _ (induceContinuous _) _ (P.induceLift U e)

end Mark
end
end KSTorus
