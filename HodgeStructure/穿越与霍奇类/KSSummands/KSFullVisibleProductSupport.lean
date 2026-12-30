import KSFullVisibleProductComponents

namespace KSVisibleProduct
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet Base Eight)
open KSTag (actual lhs rhs region)
open KSGrid (Node)
open KSOctet (space)
open KSRectangular (Total Ambient)
open KSPartition (Sections)
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSTag
variable (p q : Node)

open KSGeometricLocus (table occupied)
open KSAperture (mapped)
open DerivedCategory

abbrev base := table p.1 p.2

theorem locus (x : space) :
    (¬∀ n, ((mapped x).obj (base p)).ExactAt n) ↔
      ∃ u : actual p, x ∈ subset p u := by
  obtain ⟨x,y⟩ := x
  obtain ⟨r,rfl⟩ := KSProjection.onto 4 x
  obtain ⟨s,rfl⟩ := KSProjection.onto 5 y
  rw [product]
  exact KSGeometricLocus.locus p.1 p.2

theorem present : KSPartition.supported (division p) (base p) := by
  intro x h
  exact Classical.byContradiction fun e => (not_exists.mpr h) ((locus p x).mp e)

def components : KSFragment.Pieces (Q.obj (base p)) (actual p) :=
  KSPieceMaps.resolution _ _ (present p)

abbrev summand (u : actual p) := KSPartition.parts (division p) (base p) u

theorem precise (u : actual p) (x : space) :
    (¬∀ n, ((mapped x).obj (summand p u)).ExactAt n) ↔ x ∈ subset p u := by
  constructor
  · exact fun v => Classical.byContradiction fun d => v (KSContact.absent (present p) u d)
  intro h e
  have v := (locus p x).mpr ⟨u,h⟩
  have w := KSPartition.contains (division p) u h
  let : IsIso ((mapped x).map (KSPartition.addIn (division p) (base p) u)) :=
    KSAperture.unchanged _ (base p) w
  exact v (fun n => (e n).of_iso (asIso ((mapped x).map (KSPartition.addIn (division p) (base p) u))))

end
end KSVisibleProduct