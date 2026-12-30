import KSFullRecodeNatural

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ labels pack)
open KSDeck (Γ V)
open KSSingle (transfer move exchange coords mark)
open KSArrow (slotAt)
open KSBlock (residual)
variable (r s t : Fin 6) (b c : Bool) (z : V)

theorem cycle :
    (transfer s t).comp (transfer r s) = transfer r t := by
  apply AddMonoidHom.ext
  intro a
  change pack (exchange s t (labels (pack (exchange r s (labels a))))) =
    pack (exchange r t (labels a))
  rw [KSPlane.release,exchange,KSSingle.unpacked]
  rfl

theorem same : transfer s s = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro a
  change pack (exchange s s (labels a)) = a
  rw [exchange,KSPatch.splitGlue,KSPlane.unpack]

theorem atlas : move s t (move r s z) = move r t z := by
  rw [move,move,KSPatch.packageUnpack,exchange,KSSingle.unpacked]
  rfl

theorem project (h : slotAt s b = slotAt t c) (a : Δ) :
    mark c (transfer s t a) = mark b a := by
  rw [←KSSingle.markValue]
  change labels (pack (exchange s t (labels a))) _ = _
  rw [KSPlane.release,KSSingle.follow s t b c h,KSSingle.markValue]

theorem coordinate (h : slotAt s b = slotAt t c) (i : KSSeed.Period) :
    residual (move s t z) c i = residual z b i := by
  rw [KSBlock.residual,KSSingle.coordsMove s t b c h,KSBlock.residual]

variable {A : Type} [AddCommGroup A]

def switch : KSBar.Group A →+ KSBar.Group A := bar (transfer s t)

theorem swap : (switch s t).comp (switch (A:=A) r s) = switch r t := by
  rw [switch,switch,switch,composition,cycle]

theorem inverse : (switch s t).comp (switch (A:=A) t s) = AddMonoidHom.id _ := by
  rw [swap,switch,same,identity]

theorem relation (F : KSBar.Complex A) (x : KSBar.Group A) :
    F.D (switch s t x) = switch s t (F.D x) :=
  commute _ F x

end
end KSRecode