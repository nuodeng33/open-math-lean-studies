import KSFullStripEastUpper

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

def west : ∀ i j : Vertex, ShiftedHom (X i) (X j) (1:ℤ)
  | ⟨2,_⟩, ⟨6,_⟩ => T 0
  | ⟨5,_⟩, ⟨6,_⟩ => T 1
  | ⟨0,_⟩, ⟨2,_⟩ => T 2
  | ⟨1,_⟩, ⟨2,_⟩ => T 3
  | ⟨0,_⟩, ⟨5,_⟩ => T 4
  | ⟨1,_⟩, ⟨5,_⟩ => T 5
  | ⟨3,_⟩, ⟨0,_⟩ => T 6
  | ⟨4,_⟩, ⟨0,_⟩ => T 7
  | ⟨3,_⟩, ⟨1,_⟩ => T 8
  | ⟨4,_⟩, ⟨1,_⟩ => T 9
  | ⟨7,_⟩, ⟨3,_⟩ => T 10
  | ⟨7,_⟩, ⟨4,_⟩ => T 11
  | _, _ => 0

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem lookupWest (e : Edge) : west T (dst e) (src e) = T e := by
  fin_cases e <;> rfl

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem locateWest (i j : Vertex) (h : west T i j ≠ 0) :
    ∃ e, dst e=i ∧ src e=j := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨2,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨4,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨3,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨5,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨0,rfl,rfl⟩
  · exact (h rfl).elim
  · exact ⟨6,rfl,rfl⟩
  · exact ⟨8,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨7,rfl,rfl⟩
  · exact ⟨9,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨1,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨10,rfl,rfl⟩
  · exact ⟨11,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim

def westPairs :=
  chain (T 10) (T 6) (T 11) (T 7) ∧
  chain (T 10) (T 8) (T 11) (T 9) ∧
  chain (T 6) (T 2) (T 8) (T 3) ∧
  chain (T 6) (T 4) (T 8) (T 5) ∧
  chain (T 7) (T 2) (T 9) (T 3) ∧
  chain (T 7) (T 4) (T 9) (T 5) ∧
  chain (T 2) (T 0) (T 4) (T 1) ∧
  chain (T 3) (T 0) (T 5) (T 1)

end
end KSStrip