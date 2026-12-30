import KSFullStripWestLower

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

theorem squareWest (h : westPairs T) : complex (west T) := by
  apply collapse dst src _ (locateWest T)
  intro e g w
  rcases westCases e g w with
    ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · rw [u,v]
    exact west0 T h
  · rw [u,v]
    exact west1 T h
  · rw [u,v]
    exact west2 T h
  · rw [u,v]
    exact west3 T h
  · rw [u,v]
    exact west4 T h
  · rw [u,v]
    exact west5 T h
  · rw [u,v]
    exact west6 T h
  · rw [u,v]
    exact west7 T h

end
end KSStrip