import KSFullEquivPair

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

def family {A : Type} (u : Γ → V → A) (z : V) (m : Γ) := u m (reset m z)

omit [FiniteDimensional ℂ X] in
theorem left (u : Γ → V → Word → Box X) (h : KSFactors.removes b T u) :
    intertwines source (incoming (!b) T)
      (fun z => KSLane.start (label (!b)) (KSBlock.reduces z b (family u z))) := by
  apply start normals (normal (!b)) vertical (bars (box T)) _ (fun a i => track a (!b) i)
    (fun z => KSBlock.reduces z b (family u z))
  intro a z m x
  have t := h (reset m z) a m x
  rw [KSPlane.sectorReset,←resets] at t
  exact t

omit [FiniteDimensional ℂ X] in
theorem right (u : Γ → V → Word → Box (X →ₗ[ℂ] ℂ)) (h : KSFactors.inserts b T u) :
    intertwines (outgoing b T) target
      (fun z => KSLane.endAt (label b) (KSBlock.inserts z b (family u z))) := by
  apply finish normals (normal b) (bars (box T)) vertical _ (fun a i => track a b i)
    (fun z => KSBlock.inserts z b (family u z))
  intro a z m x
  have t := h (reset m z) a m x
  rw [KSPlane.sectorReset,←resets] at t
  exact t

end
end KSEquiv