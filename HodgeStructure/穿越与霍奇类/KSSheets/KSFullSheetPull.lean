import KSFullSheetEquations

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

open KSUnary
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {E : Pair M} {F : Pair N}

theorem pulling (P : KSSingle.Pull E F) (x : Arrow E) (i : Fin 4) (s : Word) :
    (P.apply x).letter i s = P.term (x.letter i (P.label ∘ s)) := by
  fin_cases i
  · change F.move (s 0) (P.term (x.d (P.label (s 1-s 0)) (P.label (s 2-s 1)))) =
      P.term (E.move (P.label (s 0)) (x.d (P.label (s 1)-P.label (s 0))
        (P.label (s 2)-P.label (s 1))))
    rw [map_sub,map_sub,P.agrees]
  · change F.move (s 0) (P.term (x.b (P.label (s 1-s 0)))) =
      P.term (E.move (P.label (s 0)) (x.b (P.label (s 1)-P.label (s 0))))
    rw [map_sub,P.agrees]
  · change F.move (s 0) (P.term (x.c (P.label (s 1-s 0)))) =
      P.term (E.move (P.label (s 0)) (x.c (P.label (s 1)-P.label (s 0))))
    rw [map_sub,P.agrees]
  exact (P.agrees (s 0) x.a).symm

open KSSingle (transfer move)
open KSArrow (slotAt)

theorem markTransfer (s t : Fin 6) (b c : Bool) (h : slotAt s b = slotAt t c) (a : Δ) :
    mark c (transfer s t a) = mark b a := by
  rw [←KSSingle.markValue,←KSSingle.markValue b]
  change KSPlane.labels (KSPlane.pack (KSSingle.exchange s t (KSPlane.labels a))) _ = _
  rw [KSPlane.release,KSSingle.follow s t b c h]

theorem transferSelf (s : Fin 6) (a : Δ) : transfer s s a = a := by
  change KSPlane.pack (KSSingle.exchange s s (KSPlane.labels a)) = a
  rw [KSSingle.exchange,KSPatch.splitGlue,KSPlane.unpack]

theorem shifted (s t : Fin 6) (b c : Bool) (h : slotAt s b = slotAt t c) (a : Δ) (z : V) :
    coords c (move s t (shift a z)) - displacement (mark b a) = coords b z := by
  rw [KSSingle.coordsMove _ _ _ _ h,KSCob.shiftValue,add_sub_cancel_right]

end
end KSSheet