import KSFullStripEast

namespace KSStrip
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X : Vertex → C}

variable (T : East X)

theorem eastCases (e f : Edge) (w : dst e=src f) :
    (src e=6 ∧ dst f=0) ∨
    (src e=6 ∧ dst f=1) ∨
    (src e=2 ∧ dst f=3) ∨
    (src e=2 ∧ dst f=4) ∨
    (src e=5 ∧ dst f=3) ∨
    (src e=5 ∧ dst f=4) ∨
    (src e=0 ∧ dst f=7) ∨
    (src e=1 ∧ dst f=7) := by
  revert e f
  decide +kernel

theorem east0 (h : eastPairs T) : onlyTwo X (east T) 6 0 := by
  obtain ⟨v,_,_,_,_,_,_,_⟩ := h
  apply pairSum src dst _ (locateEast T) 6 0 2 5 (by decide) (by decide +kernel)
  exact v

theorem east1 (h : eastPairs T) : onlyTwo X (east T) 6 1 := by
  obtain ⟨_,v,_,_,_,_,_,_⟩ := h
  apply pairSum src dst _ (locateEast T) 6 1 2 5 (by decide) (by decide +kernel)
  exact v

theorem east2 (h : eastPairs T) : onlyTwo X (east T) 2 3 := by
  obtain ⟨_,_,v,_,_,_,_,_⟩ := h
  apply pairSum src dst _ (locateEast T) 2 3 0 1 (by decide) (by decide +kernel)
  exact v

theorem east3 (h : eastPairs T) : onlyTwo X (east T) 2 4 := by
  obtain ⟨_,_,_,v,_,_,_,_⟩ := h
  apply pairSum src dst _ (locateEast T) 2 4 0 1 (by decide) (by decide +kernel)
  exact v

theorem east4 (h : eastPairs T) : onlyTwo X (east T) 5 3 := by
  obtain ⟨_,_,_,_,v,_,_,_⟩ := h
  apply pairSum src dst _ (locateEast T) 5 3 0 1 (by decide) (by decide +kernel)
  exact v

theorem east5 (h : eastPairs T) : onlyTwo X (east T) 5 4 := by
  obtain ⟨_,_,_,_,_,v,_,_⟩ := h
  apply pairSum src dst _ (locateEast T) 5 4 0 1 (by decide) (by decide +kernel)
  exact v

theorem east6 (h : eastPairs T) : onlyTwo X (east T) 0 7 := by
  obtain ⟨_,_,_,_,_,_,v,_⟩ := h
  apply pairSum src dst _ (locateEast T) 0 7 3 4 (by decide) (by decide +kernel)
  exact v

theorem east7 (h : eastPairs T) : onlyTwo X (east T) 1 7 := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := h
  apply pairSum src dst _ (locateEast T) 1 7 3 4 (by decide) (by decide +kernel)
  exact v

end
end KSStrip