import KSFullStratumCharts

namespace KSNative
open Filter Topology KSProjection KSRegular KSDown KSRestrict
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSPlane (Δ shift)
open KSPin (defined)
open KSInvariant (functions cut)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}
variable {H : Set V} {G : Transport W}

/-- Holomorphic sections on the locus, represented by zero off that locus.
Only the finite-dimensional coordinate fibre W, its multiplier and H are used. -/
structure Native (H : Set V) (G : Transport W) (k : Fin 6) (Ω : Domain)
    (g : above k Ω → W) : Prop where
  vanishes : ∀ z : above k Ω, z.val ∉ H → g z=0
  deckLaw : ∀ a z, g (deck a z)=G a z.val (g z)
  regular : ∀ (p : V), p ∈ above k Ω → ∃ r : V → W,
    (∀ᶠ z in 𝓝 p, FiniteAt z r) ∧
    ∀ᶠ z in 𝓝 p, ∀ t : z ∈ above k Ω, z ∈ H → g ⟨z,t⟩=r z

/-- Local comparison data with a homogeneous ambient coefficient space. -/
structure ModelAt (S : Model M) (A : Weight M) (i : ℤ) (F : Transport M)
    (q : V → M →ₗ[ℂ] W) (H : Set V) (G : Transport W) : Prop where
  zero : ∀ z, z ∉ H → ∀ x, q z x=0
  compatible : ∀ a z x, q (shift a z) (F a z x)=G a z (q z x)
  read : ∀ p x, defined p S A i x → ∃ r : V → W, (∀ᶠ z in 𝓝 p, FiniteAt z r) ∧
    ∀ᶠ z in 𝓝 p, z ∈ H → q z (x z)=r z
  lift : ∀ p r, (∀ᶠ z in 𝓝 p, FiniteAt z r) → ∃ x : V → M, defined p S A i x ∧
    ∀ᶠ z in 𝓝 p, z ∈ H → q z (x z)=r z

end
end KSNative