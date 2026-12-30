import KSFullActualProductIncidence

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

def closed (W : Selection) :=
  ∀ p q u v, linked D p q u v → W p u = true → W q v = true

theorem negativeWeight (W : Selection) (w : proper W) (g : closed D W) :
    KSTag.sum W < 0 :=
  KSTag.negative W w fun p q e u v r => g p q u v ((equivalent D p q u v).mpr ⟨e,r⟩)

def complete :=
  KSCrossGrid.realized D ∧
    (∀ e j, east D e j ≠ 0) ∧ (∀ i e, west D i e ≠ 0) ∧
    (∀ p q u v, linked D p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    ∀ W, proper W → closed D W → KSTag.sum W < 0

theorem applied : complete D :=
  ⟨KSCrossGrid.actual D,liveEast D,liveWest D,equivalent D,negativeWeight D⟩

theorem all : Nat.card (Σ p, actual p) = 71651844 ∧
    (∃ D : Tables, complete D) ∧ (∀ D : Tables, complete D) ∧
    Nat.card (Vertex × Vertex)=64 ∧ Nat.card (Edge × Edge)=144 ∧
    Nat.card ((Edge × Vertex) ⊕ (Vertex × Edge))=192 := by
  obtain ⟨⟨D,_⟩,_,c⟩ := KSCrossGrid.all
  exact ⟨KSTag.number,⟨D,applied D⟩,applied,c⟩

end
end KSActualProduct