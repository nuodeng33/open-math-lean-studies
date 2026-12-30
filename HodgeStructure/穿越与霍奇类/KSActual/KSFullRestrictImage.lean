import KSFullLocusOverview

namespace KSRestrict
open CategoryTheory Opposite KSProjection KSInvariant KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSSite (space functionsOn Sheaves)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}

/-- Values of a homogeneous coefficient along the specified part of the fibre.
The readout may vanish away from the geometric support. -/
def reads (q : V → M →ₗ[ℂ] W) (x : fixed k Ω u i) (z : above k Ω) : W :=
  q z.val (x.val.val z)

def smaller (h : Ω ≤ Ψ) (g : above k Ψ → W) (z : above k Ω) :=
  g ⟨z.val,upper k h z.property⟩

theorem readsSmaller (h : Ω ≤ Ψ) (x : fixed k Ψ u i) :
    smaller h (reads q x)=reads q (KSDown.restrict h x) := rfl

omit [AddCommGroup W] [Module ℂ W] in
theorem smallerTwice (h : Ω ≤ Ψ) (e : Ψ ≤ Θ) (g : above k Θ → W) :
    smaller h (smaller e g)=smaller (h.trans e) g := rfl

def extendsAt (k : Fin 6) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ)
    (Ω : Domain) (g : above k Ω → W) :=
  ∀ y ∈ Ω, ∃ Ψ : Domain, ∃ e : Ψ ≤ Ω, y ∈ Ψ ∧
    ∃ x : fixed k Ψ u i, smaller e g=reads q x

theorem localReadout (q : V → M →ₗ[ℂ] W) (x : fixed k Ω u i) :
    extendsAt k u q i Ω (reads q x) := fun _ t => ⟨Ω,le_rfl,t,x,rfl⟩

theorem nearby (h : Ω ≤ Ψ) {g : above k Ψ → W} (e : extendsAt k u q i Ψ g) :
    extendsAt k u q i Ω (smaller h g) := by
  intro y t
  obtain ⟨O,v,w,x,r⟩ := e y (h t)
  refine ⟨O ⊓ Ω,inf_le_right,⟨w,t⟩,KSDown.restrict inf_le_left x,?_⟩
  exact congrArg (smaller (k:=k) (inf_le_left : O ⊓ Ω ≤ O)) r

end
end KSRestrict