import KSFullLineMatrixSum

namespace KSLineMatrix
open CategoryTheory CategoryTheory.Limits KSStrip
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
open KSGrid (Node)
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X : Node → C}
    (H : ∀ j, East (fun i => X (i,j))) (V : ∀ i, West (fun j => X (i,j)))

theorem changes (e : Edge) : src e≠dst e := by
  fin_cases e <;> decide

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem eastEntry (j : Vertex) (e : Edge) : table H V (src e,j) (dst e,j)=H j e := by
  rw [table,rflRow,lookupEast,up V _ _ _ _ (changes e),add_zero]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem westEntry (i : Vertex) (e : Edge) : table H V (i,dst e) (i,src e)=V i e := by
  rw [table,rflCol,lookupWest,dn H _ _ _ _ (Ne.symm (changes e)),zero_add]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem edge (p q : Node) (e : table H V p q≠0) : KSGrid.Arrow p q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  by_cases h : row H (i,j) (k,l) = 0
  · have b : column V (i,j) (k,l)≠0 := by
      intro w
      exact e (by rw [table,h,w,add_zero])
    have t : i=k := Classical.byContradiction fun n => b (up V _ _ _ _ n)
    subst k
    rw [rflCol] at b
    obtain ⟨a,rfl,rfl⟩ := locateWest _ _ _ b
    exact .right a i
  have t : j=l := Classical.byContradiction fun n => h (dn H _ _ _ _ n)
  subst l
  rw [rflRow] at h
  obtain ⟨a,rfl,rfl⟩ := locateEast _ _ _ h
  exact .left a j

end
end KSLineMatrix