import KSFinalMtJetTop
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.MvPolynomial.Basic

namespace KSFinal
namespace MomentTrace



variable {R B ι I : Type*} [CommRing R] [CommRing B] [Algebra R B]
variable [Fintype I] [DecidableEq I]

/-- Extending one side of a determinant from basis vectors to all rows. -/
theorem full_rows (b : Module.Basis ι R B) (F : B →ₗ[R] (I → R))
    (h : ∀ u : I → ι, (Matrix.of fun i j => F (b (u i)) j).det = 0)
    (u : I → B) : (Matrix.of fun i j => F (u i) j).det = 0 := by
  let D : (I → B) →ₘₗ[R] R :=
    (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R).toMultilinearMap.compLinearMap
      (fun _ => F)
  have hd : D = 0 := by
    refine Module.Basis.ext_multilinear (fun _ => b) ?_
    intro i
    exact h i
  exact DFunLike.congr_fun hd u

noncomputable def probeRows (ℓ : B →ₗ[R] R) (v : I → B) : B →ₗ[R] (I → R) where
  toFun x i := ℓ (x * v i)
  map_add' := by intro x y; ext i; simp [add_mul]
  map_smul' := by intro a x; ext i; simp

theorem all_minors (ℓ : B →ₗ[R] R) (b : Module.Basis ι R B)
    (h : ∀ f g : I → ι, (Matrix.of fun i j => ℓ (b (f i) * b (g j))).det = 0)
    (u v : I → B) : (Matrix.of fun i j => ℓ (u i * v j)).det = 0 := by
  apply full_rows b (probeRows ℓ v) _ u
  intro f
  rw [← Matrix.det_transpose]
  have hm : (Matrix.of fun i j => probeRows ℓ v (b (f i)) j).transpose =
      Matrix.of fun i j => probeRows ℓ (fun l => b (f l)) (v i) j := by
    ext i j
    simp [probeRows, mul_comm]
  rw [hm]
  apply full_rows b (probeRows ℓ (fun l => b (f l))) _ v
  exact fun g => h g f

end MomentTrace
end KSFinal
