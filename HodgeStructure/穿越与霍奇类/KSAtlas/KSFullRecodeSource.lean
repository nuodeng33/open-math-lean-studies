import KSFullRecodeOrder

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul (Box)
open KSShift (source columns)
open KSBlock (label index residual)
open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (transfer move mark)
open KSPlane (reset Lift)
variable {M N A B : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

variable [FiniteDimensional ℂ A] {U : KSDeck.System A} (T : Lift U)
  (s t : Fin 6) (b c : Bool) {F : V → A} (x : KSSingle.Lifted c T F) (z : V) (j : Period)

def base (w : Word) : Box A := KSSheet.column T c x.val w j z

theorem baseOrder : focused (base T c x z j) :=
  (KSShift.original T c x.val j z).1

def displayed (m : Γ) := KSPush.single T m (reset m z) s t b c x

theorem series :
    displayed T s t b c x z (index b j) =
      fun w => base T c x (move s t z) j (transfer s t ∘ w) := by
  funext w i
  rw [displayed,KSPush.single,KSPlane.sectorReset,
    show mark b (index b j,0) = j from KSBlock.back b j]
  rfl

theorem fixed :
    displayed T t t c c x z (index c j) = base T c x z j := by
  rw [series,KSSingle.self,same]
  rfl

theorem agree :
    displayed T s t b c x z (index b j) =
      fun w => displayed T t t c c x (move s t z) (index c j) (transfer s t ∘ w) := by
  rw [fixed,series]

end
end KSRecode