import KSFullRealGridTests

namespace KSRealGrid
open CategoryTheory KSOuter KSTag
open scoped Matrix Manifold ContDiff
noncomputable section

open KSProbe (seen)
open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSPresent (fullLeft fullRight)
open KSDeck (planeMap surface)
open NineTable (Edge src dst)
open KSPatch (D onBase)
open KSOuter.Atlas (levelSet Base Eight)
open KSReframe (simple)
open scoped KSProbe KSSite
open KSUntie (family twistFor)
open KSIncidence (activeIndex horizontal vertical first last east west positions)
open KSGrid (Node)

variable (X : Arrows (family false)) (Y : Arrows (family true))

/-- Both tests now use the physical point itself after the actual twist and lift. -/
inductive witnessed (X : Arrows (family false)) (Y : Arrows (family true)) (z : Base Eight) :
    Node → Node → Prop
  | along (e : Edge) (j : Vertex)
      (check : ∀ p, planeMap 4 p = lhs z → seen 4 p (horizontal X e)) :
      witnessed X Y z (src e,j) (dst e,j)
  | reverse (e : Edge) (j : Vertex)
      (check : ∀ p, planeMap 5 p = rhs z → seen 5 p (vertical Y e)) :
      witnessed X Y z (j,dst e) (j,src e)

def linked (p q : Node) (u : actual p) (v : actual q) :=
  (u.val ∩ v.val).Nonempty ∧ ∀ z ∈ u.val ∩ v.val, witnessed X Y z p q

end
end KSRealGrid