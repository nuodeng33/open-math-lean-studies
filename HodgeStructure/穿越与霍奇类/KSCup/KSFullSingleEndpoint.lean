import KSFullSingleTransition

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ labels)
open KSDeck (Γ V input slots)
open KSSeed KSOuter
open KSArrow (slotAt)

def coords (b : Bool) (z : V) : KSSeed.Pair :=
  (z (KSUnary.first b),z (KSUnary.second b))

theorem equationAt {E : Type} [AddCommGroup E] (s : Fin 6) (b : Bool) (x : Four → E) :
    KSPatch.split s x (if b then 1 else 0) = (KSPatch.tuple x).h (slotAt s b) := by
  cases b <;> rfl

theorem follow (s t : Fin 6) (b c : Bool) (h : slotAt s b = slotAt t c)
    {E : Type} [AddCommGroup E] (x : Four → E) :
    exchange s t x (if c then 1 else 0) = x (if b then 1 else 0) := by
  rw [exchange,equationAt,←h,←equationAt,KSPatch.splitGlue]

theorem actualCoord (b : Bool) (z : V) :
    KSPatch.arrange z (if b then 1 else 0) = coords b z := by cases b <;> rfl

theorem coordsMove (s t : Fin 6) (b c : Bool) (h : slotAt s b = slotAt t c) (z : V) :
    coords c (move s t z) = coords b z := by
  rw [←actualCoord,move,KSPatch.packageUnpack,follow s t b c h,actualCoord]

theorem markValue (b : Bool) (a : Δ) : labels a (if b then 1 else 0) = mark b a := by
  cases b <;> rfl

theorem markIndex (s t : Fin 6) (b c : Bool) (h : slotAt s b = slotAt t c) (a : Δ) :
    project c (index s t a) = index s t a := by
  apply (test _ _).mpr
  rw [←markValue]
  change labels (KSPlane.pack (exchange s t (labels (0,a.2)))) _ = _
  rw [KSPlane.release,follow s t b c h,markValue]
  cases b <;> rfl

theorem normalMove (s t : Fin 6) (b c : Bool) (h : slotAt s b = slotAt t c) (z : V) :
    KSReframe.normal c (move s t z) ↔ KSReframe.normal b z := by
  rw [KSUnary.locus,KSUnary.locus]
  have e := coordsMove s t b c h z
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  unfold coords at p q
  dsimp only at p q
  rw [p,q]

theorem rowMove (s t : Fin 6) (z : V) :
    KSReframe.slot t (move s t z) = KSReframe.slot s z := by
  apply (Function.LeftInverse.injective KSPatch.tupleVec)
  rw [KSReframe.rowVector,KSReframe.rowVector,move,KSPatch.packageUnpack,unpacked]

end
end KSSingle