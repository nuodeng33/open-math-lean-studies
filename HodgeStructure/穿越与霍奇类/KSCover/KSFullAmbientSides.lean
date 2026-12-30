import KSFullAmbientDual

namespace KSAmbient
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm KSKoszul KSLive

def begins (b : Bool) (p : KSPatch.D) :=
  ∀ (u : KSCov.Choices) (r i : Bool),
    let v := KSPatch.physical b 4 p
    let L := KSPatch.source b u
    let q := if i then g else f
    either b ⟨both f g,linear q,fromAt L v i⟩ ∧
    either b ⟨linear q,0,inAt (L.enter v r i)⟩

def ends (b : Bool) (p : KSPatch.D) :=
  ∀ (u : KSCov.Choices) (r i : Bool),
    let v := KSPatch.physical b 5 p
    let L := KSPatch.source b u
    let q := if i then g else f
    either b ⟨0,linear q,point (L.leave v r i)⟩ ∧
    either b ⟨linear q,both f g,outAt (I:=Fin 2) i⟩

theorem before (b : Bool) (p : KSPatch.D) (h : initial b p) : begins b p := by
  intro u r i
  have c := h u r i
  let q := if i then g else f
  exact ⟨concrete b _ _ _ (productSquare f g) (differential q) c.1,
         concrete b _ _ _ (differential q) (fun _ => rfl) c.2⟩

theorem afterEnd (b : Bool) (p : KSPatch.D) (h : KSLive.final b p) : ends b p := by
  intro u r i
  have c := h u r i
  let q := if i then g else f
  exact ⟨concrete b _ _ _ (fun _ => rfl) (differential q) c.1,
         concrete b _ _ _ (differential q) (productSquare f g) c.2⟩

end
end KSAmbient