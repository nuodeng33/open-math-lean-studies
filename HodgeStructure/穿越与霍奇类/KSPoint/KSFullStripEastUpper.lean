import KSFullStripEastLower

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

theorem squareEast (h : eastPairs T) : complex (east T) := by
  apply collapse src dst _ (locateEast T)
  intro e g w
  rcases eastCases e g w with
    ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · rw [u,v]
    exact east0 T h
  · rw [u,v]
    exact east1 T h
  · rw [u,v]
    exact east2 T h
  · rw [u,v]
    exact east3 T h
  · rw [u,v]
    exact east4 T h
  · rw [u,v]
    exact east5 T h
  · rw [u,v]
    exact east6 T h
  · rw [u,v]
    exact east7 T h

end
end KSStrip