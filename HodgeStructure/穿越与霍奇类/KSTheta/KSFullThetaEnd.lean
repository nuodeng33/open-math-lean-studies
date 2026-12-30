import KSFullThetaReverse

namespace KSSeed
open KSTorus Complex
open scoped Matrix Manifold ContDiff
noncomputable section

theorem seeds (j : Bool) :
    let U := before j
    let L := mid j
    ContMDiffVectorBundle ω Column U.bundle.Fiber 𝓘(ℂ,P.Space) ∧
    (∀ x, Module.finrank ℂ (U.bundle.Fiber x)=2) ∧
    (∀ g, U.bundleEnd g → ∃ r : ℂ, ∀ x, g x = r • (1:R2)) ∧
    (∀ f, U.splitting f → False) ∧
    (∀ x, (doubled L).matrix x = U.matrix (lambda x)) ∧
    ContMDiffVectorBundle ω Column L.finalBundle.Fiber 𝓘(ℂ,P.Space) ∧
    (∀ x, Module.finrank ℂ (L.finalBundle.Fiber x)=2) ∧
    (∀ a x, (L.twist a x).det=1) ∧
    (∀ i k x u v, L.finalBundle.coordChange i k x ![u,0] =
       ![(L.factor (shift i k x) (localZ i x))⁻¹^2*u,0] ∧
       (L.finalBundle.coordChange i k x v) 1 =
         L.factor (shift i k x) (localZ i x)^2 * v 1) ∧
    (∀ g : Pair → R2, (∀ i k, Differentiable ℂ (fun x => g x i k)) →
       (∀ a x, g (x+displacement a) * L.twist a x = L.twist a x * g x) →
         ∃ r : ℂ, ∀ x, g x = r • (1:R2)) ∧
    (∀ f : Pair → Column, (∀ i, Differentiable ℂ (fun x => f x i)) →
       (∀ x, f x 1 = 1) →
       (∀ a x, L.twist a x *ᵥ f x = L.factor a x ^ 2 • f (x+displacement a)) → False) ∧
    2*(D j).det = -2 ∧ degree (D j) = 1 ∧
    liftMatrixᴴ * D j * liftMatrix = (2:ℂ) • K j ∧ 2*(K j).det = -16 := by
  let U := before j
  let L := mid j
  exact ⟨U.vector,U.rank,fun _ h => U.simple h,fun _ h => U.noSection h,acts j,
    L.finalVector,L.finalRank,L.detOne,L.finalExtension,fun _ => L.twistSimple,
    fun _ => L.twistNoSection,(firstIntersection _).2.1,(firstIntersection _).2.2,
    (secondIntersection _).1,(secondIntersection _).2.2⟩

end
end KSSeed
