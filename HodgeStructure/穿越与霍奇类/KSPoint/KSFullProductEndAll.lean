import KSFullProductEndShape

namespace KSProductEnd
open CategoryTheory KSVisibleProduct KSGlobalBlock KSLineMatrix
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
open KSGrid (Node)
open KSTag (actual Selection proper)
open KSReceipt (Tables)
open KSRectangular (Total Ambient)
open KSFragment (Pieces cell)
open KSStrip (East West eastPairs westPairs)
open DerivedCategory CategoryTheory.Limits
open scoped KSPartition KSOctet KSTag
variable (D : Tables)

def admissible (f : ShiftedHom Whole Whole (1:ℤ)) :=
  f.comp f (show (1:ℤ)+1=2 by decide)=0 ∧
  ∀ x y, cell fineParts fineParts f x y≠0 → KSGrid.height y.1=KSGrid.height x.1+1

def respects (f : ShiftedHom Whole Whole (1:ℤ)) (W : Selection) :=
  ∀ p q u v, cell fineParts fineParts f ⟨p,u⟩ ⟨q,v⟩≠0 → W p u=true → W q v=true

def stableTest (f : ShiftedHom Whole Whole (1:ℤ)) :=
  ∀ W, proper W → respects f W → KSTag.sum W<0

theorem admissibleArrow : admissible (arrow D) := ⟨nil D,grade D⟩

theorem strictArrow : stableTest (arrow D) := strict D

theorem resolved :
    admissible (arrow D) ∧ stableTest (arrow D) ∧ arrow D ≠ 0 ∧
    ∀ p q u v, read D ⟨p,u⟩ ⟨q,v⟩≠0 ↔
      KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty :=
  ⟨admissibleArrow D,strictArrow D,active D,detects D⟩

theorem all :
    Nat.card Index=71651844 ∧
    (∃ f : ShiftedHom Whole Whole (1:ℤ), f≠0 ∧ admissible f ∧ stableTest f) ∧
    ∀ D : Tables, admissible (arrow D) ∧ stableTest (arrow D) ∧ arrow D ≠ 0 ∧
      ∀ p q u v, read D ⟨p,u⟩ ⟨q,v⟩≠0 ↔
        KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  obtain ⟨m,_,_,_,⟨E,_⟩,_⟩ := KSJointCuts.all
  exact ⟨m,⟨arrow E,active E,admissibleArrow E,strictArrow E⟩,resolved⟩

end
end KSProductEnd