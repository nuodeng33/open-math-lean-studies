import KSFullRealGridArrows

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

variable {X : Arrows (family false)} {Y : Arrows (family true)}
    (h : fullLeft X) (k : fullRight Y)

include h k in
theorem every {p q : Node} (a : KSGrid.Arrow p q) (u : actual p) (v : actual q)
    (z : Base Eight) (d : z ∈ u.val ∩ v.val) : witnessed X Y z p q := by
  cases a with
  | left e j =>
    apply witnessed.along
    intro y r
    apply (readLeft h e _ y r).mpr
    by_cases h₀ : e.val < 6
    · rw [activeIndex,ite_eq_left h₀]
      exact (positions u z d.1).1
    rw [activeIndex,ite_eq_right h₀]
    exact (positions v z d.2).1
  | right e j =>
    apply witnessed.reverse
    intro y r
    apply (readRight k e _ y r).mpr
    by_cases h₀ : e.val < 6
    · rw [activeIndex,ite_eq_left h₀]
      exact (positions v z d.2).2
    rw [activeIndex,ite_eq_right h₀]
    exact (positions u z d.1).2

include h k in
theorem equivalent (p q : Node) (u : actual p) (v : actual q) :
    linked X Y p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  refine ⟨?_,fun e => ⟨e.2,every h k e.1 u v⟩⟩
  rintro ⟨m,r⟩
  refine ⟨?_,m⟩
  obtain ⟨z,t⟩ := m
  cases r z t with
  | along e j => exact .left e j
  | reverse e j => exact .right e j

def closedUnder (X : Arrows (family false)) (Y : Arrows (family true)) (W : Selection) :=
  ∀ p q u v, linked X Y p q u v → W p u = true → W q v = true

include h k in
theorem negative (W : Selection) (w : proper W) (g : closedUnder X Y W) :
    KSTag.sum W < 0 :=
  KSTag.negative W w fun p q e u v r => g p q u v ((equivalent h k p q u v).mpr ⟨e,r⟩)

end
end KSRealGrid