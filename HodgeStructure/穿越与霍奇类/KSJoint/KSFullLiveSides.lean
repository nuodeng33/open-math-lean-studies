import KSFullLiveMaps

namespace KSLive
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm
open scoped KSOuter.Atlas

def initial (b : Bool) (p : KSPatch.D) :=
  ∀ (u : KSCov.Choices) (r i : Bool),
    let v := KSPatch.physical b 4 p
    let L := KSPatch.source b u
    let q := if i then g else f
    visible b (both f g) (linear q) (fromAt L v i) ∧
    visible b (linear q) 0 (inAt (L.enter v r i))

def final (b : Bool) (p : KSPatch.D) :=
  ∀ (u : KSCov.Choices) (r i : Bool),
    let v := KSPatch.physical b 5 p
    let L := KSPatch.source b u
    let q := if i then g else f
    visible b 0 (linear q) (point (L.leave v r i)) ∧
    visible b (linear q) (both f g) (outAt (I:=Fin 2) i)

theorem bothFirst (b : Bool) (p : KSPatch.D) (h : KSPatch.exits b p) : initial b p := by
  intro u r i
  let v := KSPatch.physical b 4 p
  let L := KSPatch.source b u
  let q := if i then g else f
  have t := h u r i
  exact ⟨reflects b (both f g) (linear q) (fromAt L v i) (L.startClosed v f g i) t.1,
    reflects b (linear q) 0 (inAt (L.enter v r i)) (inClosed _ q) t.2⟩

theorem bothLast (b : Bool) (p : KSPatch.D) (h : KSPatch.arrives b p) : final b p := by
  intro u r i
  let v := KSPatch.physical b 5 p
  let L := KSPatch.source b u
  let q := if i then g else f
  have t := h u r i
  exact ⟨reflects b 0 (linear q) (point (L.leave v r i)) (pointClosed _ q) t.1,
    reflects b (linear q) (both f g) (outAt (I:=Fin 2) i)
      (Reflection.endClosed f g i) t.2⟩

end
end KSLive