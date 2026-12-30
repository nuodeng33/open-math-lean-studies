import KSFullPointUpperLocal

namespace KSPointUpper
open CategoryTheory CategoryTheory.Limits KSProductEnd
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSGrid (Node Labels)
open KSTag (actual Selection)
open KSVisibleProduct (subset)
open KSJointCuts (stalk)
open KSOctet (space)
open KSFragment (cell)
open KSPointPlan (sites)
open scoped KSTag KSOctet KSRealStalk KSSlit KSJointCuts
variable (D : Tables)

abbrev Arrow := ShiftedHom Whole Whole (1:ℤ)
variable {J : Type} (probe : J → space) (f g : Arrow)

/-- Equality of the complete degree-one morphisms observed at chosen points. -/
def agrees := ∀ j, (stalk (probe j)).map f=(stalk (probe j)).map g

theorem componentsAgree (e : agrees probe f g) (x y : Index) (j : J) :
    (stalk (probe j)).map (cell fineParts fineParts f x y) =
      (stalk (probe j)).map (cell fineParts fineParts g x y) := by
  simp only [cell,Functor.map_comp,e j]

theorem retain (e : agrees sites (arrow D) g) (p q : Node)
    (u : actual p) (v : actual q) (w : read D ⟨p,u⟩ ⟨q,v⟩≠0) :
    cell fineParts fineParts g ⟨p,u⟩ ⟨q,v⟩≠0 := by
  obtain ⟨r,t⟩ := captured D p q u v w
  intro z
  apply t
  unfold KSProductEnd.read
  rw [componentsAgree _ _ _ e _ _ r,z,Functor.map_zero]

theorem positive (e : agrees sites (arrow D) g) : stableTest g := by
  intro W w c
  apply strict D W w
  intro p q u v t
  exact c _ _ _ _ (retain D g e p q u v t)

def certificate := ∀ g, admissible g → agrees probe f g → stableTest g
def unconditional := ∀ g, agrees probe f g → stableTest g

theorem upper : unconditional sites (arrow D) := positive D

theorem certificateOf (u : unconditional probe f) : certificate probe f := fun g _ => u g

end
end KSPointUpper