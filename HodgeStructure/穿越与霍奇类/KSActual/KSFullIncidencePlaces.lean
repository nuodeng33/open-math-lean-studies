import KSFullIncidenceRows

namespace KSIncidence
open CategoryTheory KSOuter KSTag
open scoped Matrix Manifold ContDiff
noncomputable section

open KSProbe (diagram seen)
open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSPrecise (fullLeft fullRight)
open KSDeck (planeMap surface)
open NineTable (Edge src dst)
open KSPatch (D onBase)
open KSOuter.Atlas (levelSet Base Eight)
open KSReframe (simple)
open scoped KSProbe KSSite

variable (b : Bool) (x : D)

theorem west (i : Bool) :
    simple 4 i (onBase b x) ↔ x ∈ levelSet (vertex b (if i then 5 else 2)) := by
  cases i
  · exact (KSReframe.allFour _).1.trans (KSPatch.criterion b 0 x).symm
  exact (KSReframe.allFour _).2.1.trans (KSPatch.criterion b 3 x).symm

theorem east (j : Bool) :
    simple 5 j (onBase b x) ↔ x ∈ levelSet (vertex b (if j then 4 else 3)) := by
  cases j
  · exact (KSReframe.allFour _).2.2.1.trans (KSPatch.criterion b 1 x).symm
  exact (KSReframe.allFour _).2.2.2.trans (KSPatch.criterion b 2 x).symm

theorem first :
    onBase b x ∈ surface 4 ↔ x ∈ levelSet (vertex b 6) := by
  rw [KSAmbient.atZone]
  have u := KSPatch.crossing b 4 x
  exact u.trans ⟨fun m => ⟨fun _ => m.1,fun _ => m.2⟩,
    fun m => ⟨m.1 rfl,m.2 rfl⟩⟩

theorem last :
    onBase b x ∈ surface 5 ↔ x ∈ levelSet (vertex b 7) := by
  rw [KSAmbient.atZone]
  have u := KSPatch.crossing b 5 x
  exact u.trans ⟨fun m => ⟨fun _ => m.1,fun _ => m.2⟩,
    fun m => ⟨m.1 rfl,m.2 rfl⟩⟩

end
end KSIncidence