import KSFullPatchGauges

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSHol KSGerm KSKoszul

def exits (b : Bool) (p : D) :=
  ∀ (u : KSCov.Choices) (r i : Bool),
    let v := physical b 4 p
    let L := source b u
    let q := if i then g else f
    (¬ nullOne KSGerm.R (product f g) (KSKoszul.D q) (L.startLeg v i)) ∧
    (¬ nullOne KSGerm.R (KSKoszul.D q) (fun _ => 0) (fun x => L.enter v r i (x 0)))

def arrives (b : Bool) (p : D) :=
  ∀ (u : KSCov.Choices) (r i : Bool),
    let v := physical b 5 p
    let L := source b u
    let q := if i then g else f
    (¬ nullOne KSGerm.R (fun _ => 0) (KSKoszul.D q) (fun x => bottom (L.leave v r i x))) ∧
    (¬ nullOne KSGerm.R (KSKoszul.D q) (product f g) (KSLocal.Reflection.endLeg (I:=Fin 2) (R:=KSGerm.R) i))

theorem physicalMeeting (b : Bool) (p : D) (k : Fin 6)
    (h : (tuple (onBase b p)).meets k) : (physical b k p).meets k := by
  rw [given b k p h]
  exact (KSLocal.Chart.transverseCoordinates _ _ _).1

theorem exitArrows (b : Bool) (p : D)
    (h : p ∈ firstSheet b 4 ∩ secondSheet b 4) : exits b p :=
  fun u r i => startPair (source b u) _ 0
    (physicalMeeting b p 4 ((crossing b 4 p).mpr h)) r i

theorem arrivalArrows (b : Bool) (p : D)
    (h : p ∈ firstSheet b 5 ∩ secondSheet b 5) : arrives b p :=
  fun u r i => endPair (source b u) _ 0
    (physicalMeeting b p 5 ((crossing b 5 p).mpr h)) r i

theorem everywhere (b : Bool) (p : D) (k : Fin 6)
    (h : p ∈ firstSheet b k ∩ secondSheet b k) : holds b p k :=
  valid b p k ((crossing b k p).mpr h)

end
end KSPatch