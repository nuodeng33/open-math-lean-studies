import KSFullNativeExtract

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

variable (h : ModelAt S A i F q H G) {g : above k Ω → W}

include h in
theorem saturate (v : Native H G k Ω g) (x : fixed k Ψ u i) (O : KSSections.Open)
    (c : O ≤ above k Ω) (d : O ≤ above k Ψ)
    (e : ∀ z, ∀ b : z ∈ O, g ⟨z,c b⟩=reads q x ⟨z,d b⟩)
    (s : image k O ≤ Ω) (t : image k O ≤ Ψ) :
    smaller s g=reads q (KSDown.restrict t x) := by
  funext z
  obtain ⟨r,l,a⟩ := (membership.mp z.property : planeMap k z.val ∈ image k O)
  let w : above k (image k O) := ⟨r,enclosed k O l⟩
  obtain ⟨j,b,_⟩ := (free w z).mp (Subtype.ext a)
  subst z
  let w₁ : above k Ω := ⟨r,c l⟩
  let w₂ : above k Ψ := ⟨r,d l⟩
  change g (deck j w₁)=reads q x (deck j w₂)
  rw [v.deckLaw,reads,x.property]
  exact (congrArg (G j r) (e r l)).trans (h.compatible j r _).symm

theorem project (O : KSSections.Open) (c : O ≤ above k Ω) :
    image k O ≤ Ω := by
  rintro _ ⟨z,t,rfl⟩
  exact c t

end
end KSNative