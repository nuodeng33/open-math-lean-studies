import KSFullStripEight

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

def east : ∀ i j : Vertex, ShiftedHom (X i) (X j) (1:ℤ)
  | ⟨6,_⟩, ⟨2,_⟩ => T 0
  | ⟨6,_⟩, ⟨5,_⟩ => T 1
  | ⟨2,_⟩, ⟨0,_⟩ => T 2
  | ⟨2,_⟩, ⟨1,_⟩ => T 3
  | ⟨5,_⟩, ⟨0,_⟩ => T 4
  | ⟨5,_⟩, ⟨1,_⟩ => T 5
  | ⟨0,_⟩, ⟨3,_⟩ => T 6
  | ⟨0,_⟩, ⟨4,_⟩ => T 7
  | ⟨1,_⟩, ⟨3,_⟩ => T 8
  | ⟨1,_⟩, ⟨4,_⟩ => T 9
  | ⟨3,_⟩, ⟨7,_⟩ => T 10
  | ⟨4,_⟩, ⟨7,_⟩ => T 11
  | _, _ => 0

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem lookupEast (e : Edge) : east T (src e) (dst e) = T e := by
  fin_cases e <;> rfl

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem locateEast (i j : Vertex) (h : east T i j ≠ 0) :
    ∃ e, src e=i ∧ dst e=j := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨6,rfl,rfl⟩
  · exact ⟨7,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨8,rfl,rfl⟩
  · exact ⟨9,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨2,rfl,rfl⟩
  · exact ⟨3,rfl,rfl⟩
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
  · exact (h rfl).elim
  · exact ⟨10,rfl,rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact ⟨11,rfl,rfl⟩
  · exact ⟨4,rfl,rfl⟩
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

def eastPairs :=
  chain (T 0) (T 2) (T 1) (T 4) ∧
  chain (T 0) (T 3) (T 1) (T 5) ∧
  chain (T 2) (T 6) (T 3) (T 8) ∧
  chain (T 2) (T 7) (T 3) (T 9) ∧
  chain (T 4) (T 6) (T 5) (T 8) ∧
  chain (T 4) (T 7) (T 5) (T 9) ∧
  chain (T 6) (T 10) (T 7) (T 11) ∧
  chain (T 8) (T 10) (T 9) (T 11)

end
end KSStrip