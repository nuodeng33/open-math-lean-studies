import KSFullIncidenceTests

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

open KSGrid (Node)


theorem positions {p : Node} (u : actual p) (z : Base Eight) (h : z ∈ u.val) :
    lhs z ∈ levelSet (vertex false p.1) ∧ rhs z ∈ levelSet (vertex true p.2) := by
  obtain ⟨r,rfl⟩ := indexOnto p u
  have e : z ∈ sheet p r := h
  rw [setUnion,setUnion]
  exact ⟨Set.mem_iUnion.mpr ⟨r.1,e.1⟩,Set.mem_iUnion.mpr ⟨r.2,e.2⟩⟩

variable (X : Arrows (diagram false)) (Y : Arrows (diagram true))

/-- Test the actual one-sided morphism at every lift above the observation point.
The two factors have not been tensor-multiplied here. -/
inductive witnessed (X : Arrows (diagram false)) (Y : Arrows (diagram true)) (z : Base Eight) : Node → Node → Prop
  | along (e : Edge) (j : Vertex)
      (check : ∀ p, planeMap 4 p = onBase false (lhs z) → seen 4 p (horizontal X e)) :
      witnessed X Y z (src e,j) (dst e,j)
  | reverse (e : Edge) (j : Vertex)
      (check : ∀ p, planeMap 5 p = onBase true (rhs z) → seen 5 p (vertical Y e)) :
      witnessed X Y z (j,dst e) (j,src e)

def linked (p q : Node) (u : actual p) (v : actual q) :=
  (u.val ∩ v.val).Nonempty ∧ ∀ z ∈ u.val ∩ v.val, witnessed X Y z p q

end
end KSIncidence