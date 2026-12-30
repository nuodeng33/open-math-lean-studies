import KSFullActualProductLive

namespace KSActualProduct
open CategoryTheory KSCocycleRows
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
open KSCrossGrid (signedInput horizontal vertical)
open KSFixedSide (readLeft readRight)
open scoped KSSite KSOctet KSProbe KSSlit
variable (D : Tables)

theorem existsLevel (b : Bool) (s : Vertex) : (levelSet (vertex b s)).Nonempty := by
  have u : Nonempty KSGrid.Labels := Fintype.card_pos_iff.mp
    (by rw [KSGrid.labelCount];decide)
  obtain ⟨r⟩ := u
  let i := KSGrid.tag (s,s) r
  cases b
  · exact ⟨KSTag.reference false s i.1,KSTag.atOrigin false s i.1⟩
  exact ⟨KSTag.reference true s i.2,KSTag.atOrigin true s i.2⟩

theorem liveEast (e : Edge) (j : Vertex) : east D e j ≠ 0 := by
  obtain ⟨s,h⟩ := existsLevel false (activeIndex e)
  obtain ⟨t,g⟩ := existsLevel true j
  obtain ⟨p,rfl⟩ := KSProjection.onto 4 s
  obtain ⟨q,rfl⟩ := KSProjection.onto 5 t
  intro z
  apply detectEast D e j p q h g
  rw [z,Functor.map_zero]

theorem liveWest (j : Vertex) (e : Edge) : west D j e ≠ 0 := by
  obtain ⟨s,h⟩ := existsLevel false j
  obtain ⟨t,g⟩ := existsLevel true (activeIndex e)
  obtain ⟨p,rfl⟩ := KSProjection.onto 4 s
  obtain ⟨q,rfl⟩ := KSProjection.onto 5 t
  intro z
  apply detectWest D j e p q h g
  rw [z,Functor.map_zero]

end
end KSActualProduct