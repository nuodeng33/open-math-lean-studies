import KSFullJointCutsWest

namespace KSJointCuts
open CategoryTheory KSVisibleProduct
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSReceipt (Tables)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet Base Eight)
open KSSeed (before)
open KSIncidence (activeIndex positions)
open KSTag (lhs rhs actual Selection proper)
open KSGrid (Node)
open NineTable (Edge src dst)
open KSFixedSide (readLeft readRight)
open DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSTag
variable (D : Tables)

def cancels (a b c d : Node)
    (f : ShiftedHom (Q.obj (base a)) (Q.obj (base b)) (1:ℤ))
    (g : ShiftedHom (Q.obj (base b)) (Q.obj (base d)) (1:ℤ))
    (r : ShiftedHom (Q.obj (base a)) (Q.obj (base c)) (1:ℤ))
    (s : ShiftedHom (Q.obj (base c)) (Q.obj (base d)) (1:ℤ)) : Prop :=
  ∀ (u : actual a) (v : actual d),
    (∑ j, (KSFragment.cell (components a) (components b) f u j).comp
      (KSFragment.cell (components b) (components d) g j v) (show (1:ℤ)+1=2 by decide)) +
    (∑ j, (KSFragment.cell (components a) (components c) r u j).comp
      (KSFragment.cell (components c) (components d) s j v) (show (1:ℤ)+1=2 by decide)) = 0

theorem via {a b c d : Node}
    {f : ShiftedHom (Q.obj (base a)) (Q.obj (base b)) (1:ℤ)}
    {g : ShiftedHom (Q.obj (base b)) (Q.obj (base d)) (1:ℤ)}
    {r : ShiftedHom (Q.obj (base a)) (Q.obj (base c)) (1:ℤ)}
    {s : ShiftedHom (Q.obj (base c)) (Q.obj (base d)) (1:ℤ)}
    (e : f.comp g (show (1:ℤ)+1=2 by decide)+r.comp s (show (1:ℤ)+1=2 by decide)=0) :
    cancels a b c d f g r s :=
  KSFragment.preserves (components a) (components b) (components d) (components c)
    f g _ r s e

theorem mixed (a b : Edge) :
    cancels (src a,dst b) (dst a,dst b) (src a,src b) (dst a,src b)
      (KSActualProduct.east D a (dst b)) (KSActualProduct.west D (dst a) b)
      (KSActualProduct.west D (src a) b) (KSActualProduct.east D a (src b)) :=
  via ((KSCrossGrid.actual D).2.2 a b)

end
end KSJointCuts