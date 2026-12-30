import KSFullEquivDouble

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
theorem firstAt (h : KSFactors.emits b T S u)
    (v : ∀ z, depends b (family u z)) (a : Δ) (z : V) (m : Γ) (x : KSBlock.singleBar X) :
    middle S a z (KSBlock.emits z b (family u z) (label b m) x)=
      KSBlock.emits (shift a z) b (family u (shift a z)) (label b (m+normals a))
        (bars (box T) a z x) := by
  have t := h (reset m z) a m x
  rw [KSPlane.sectorReset,←resets] at t
  rw [KSBlock.actualOut z b _ (v z),KSBlock.actualOut (shift a z) b _ (v _)]
  exact t

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem first (h : KSFactors.emits b T S u)
    (v : ∀ z, depends b (family u z)) :
    intertwines (incoming b T) (middle S)
      (fun z => KSLane.out (KSBlock.emits z b (family u z))) := by
  apply out (normal b) (bars (box T)) (middle S) (fun z => KSBlock.emits z b (family u z))
  intro a z i x
  have q := firstAt b T S u h v a z (index b i) x
  rw [track,KSBlock.back] at q
  exact q

end
end KSEquiv