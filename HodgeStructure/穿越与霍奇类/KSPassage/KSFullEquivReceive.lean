import KSFullEquivEmit

namespace KSEquiv
open KSTranslate KSLane
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift Δ shift reset sector)
open KSBlock (label depends index)
open KSKoszul (Box)
open KSUnary (Word)
open KSSeed (Period)
variable {X Y : Type}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {U : KSDeck.System X} {W : KSDeck.System Y}
    (b : Bool) (T : Lift U) (S : Lift W)

variable (u : Γ → V → Word → Box (X →ₗ[ℂ] Y))

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem secondAt (h : KSFactors.absorbs b T S u)
    (v : ∀ z, depends b (family u z)) (a : Δ) (z : V) (m : Γ) (x : KSRidge.P X) :
    bars (box S) a z (KSBlock.receives z b (family u z) (label b m) x)=
      KSBlock.receives (shift a z) b (family u (shift a z)) (label b (m+normals a))
        (middle T a z x) := by
  have t := h (reset m z) a m x
  rw [KSPlane.sectorReset,←resets] at t
  rw [KSBlock.actualIn z b _ (v z),KSBlock.actualIn (shift a z) b _ (v _)]
  exact t

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem second (h : KSFactors.absorbs b T S u)
    (v : ∀ z, depends b (family u z)) :
    intertwines (middle T) (outgoing b S)
      (fun z => KSLane.into (KSBlock.receives z b (family u z))) := by
  apply into (normal b) (middle T) (bars (box S)) (fun z => KSBlock.receives z b (family u z))
  intro a z i x
  have q := secondAt b T S u h v a z (index b i) x
  rw [track,KSBlock.back] at q
  exact q

end
end KSEquiv