import KSFullStripWest

namespace KSStrip
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X : Vertex → C}

variable (T : West X)

theorem westCases (e f : Edge) (w : src e=dst f) :
    (dst e=7 ∧ src f=0) ∨
    (dst e=7 ∧ src f=1) ∨
    (dst e=3 ∧ src f=2) ∨
    (dst e=3 ∧ src f=5) ∨
    (dst e=4 ∧ src f=2) ∨
    (dst e=4 ∧ src f=5) ∨
    (dst e=0 ∧ src f=6) ∨
    (dst e=1 ∧ src f=6) := by
  revert e f
  decide +kernel

theorem west0 (h : westPairs T) : onlyTwo X (west T) 7 0 := by
  obtain ⟨v,_,_,_,_,_,_,_⟩ := h
  apply pairSum dst src _ (locateWest T) 7 0 3 4 (by decide) (by decide +kernel)
  exact v

theorem west1 (h : westPairs T) : onlyTwo X (west T) 7 1 := by
  obtain ⟨_,v,_,_,_,_,_,_⟩ := h
  apply pairSum dst src _ (locateWest T) 7 1 3 4 (by decide) (by decide +kernel)
  exact v

theorem west2 (h : westPairs T) : onlyTwo X (west T) 3 2 := by
  obtain ⟨_,_,v,_,_,_,_,_⟩ := h
  apply pairSum dst src _ (locateWest T) 3 2 0 1 (by decide) (by decide +kernel)
  exact v

theorem west3 (h : westPairs T) : onlyTwo X (west T) 3 5 := by
  obtain ⟨_,_,_,v,_,_,_,_⟩ := h
  apply pairSum dst src _ (locateWest T) 3 5 0 1 (by decide) (by decide +kernel)
  exact v

theorem west4 (h : westPairs T) : onlyTwo X (west T) 4 2 := by
  obtain ⟨_,_,_,_,v,_,_,_⟩ := h
  apply pairSum dst src _ (locateWest T) 4 2 0 1 (by decide) (by decide +kernel)
  exact v

theorem west5 (h : westPairs T) : onlyTwo X (west T) 4 5 := by
  obtain ⟨_,_,_,_,_,v,_,_⟩ := h
  apply pairSum dst src _ (locateWest T) 4 5 0 1 (by decide) (by decide +kernel)
  exact v

theorem west6 (h : westPairs T) : onlyTwo X (west T) 0 6 := by
  obtain ⟨_,_,_,_,_,_,v,_⟩ := h
  apply pairSum dst src _ (locateWest T) 0 6 2 5 (by decide) (by decide +kernel)
  exact v

theorem west7 (h : westPairs T) : onlyTwo X (west T) 1 6 := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := h
  apply pairSum dst src _ (locateWest T) 1 6 2 5 (by decide) (by decide +kernel)
  exact v

end
end KSStrip