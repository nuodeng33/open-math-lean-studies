import KSFullLineMatrixCross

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

theorem mixed (h : signs H V) (p q : Node) :
    product (row H) (column V) p q + product (column V) (row H) p q=0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  rw [rowColumn,columnRow]
  by_cases e : ∃ a, src a=i ∧ dst a=k
  · obtain ⟨a,rfl,rfl⟩ := e
    by_cases t : ∃ b, dst b=j ∧ src b=l
    · obtain ⟨b,rfl,rfl⟩ := t
      rw [lookupEast,lookupEast,lookupWest,lookupWest]
      exact h a b
    have z (m : Vertex) : west (V m) j l=0 :=
      Classical.byContradiction fun n => t (locateWest _ _ _ n)
    rw [z,z,ShiftedHom.comp_zero,ShiftedHom.zero_comp,add_zero]
  have z (m : Vertex) : east (H m) i k=0 :=
    Classical.byContradiction fun n => e (locateEast _ _ _ n)
  rw [z,z,ShiftedHom.zero_comp,ShiftedHom.comp_zero,add_zero]

def Rules :=
  (∀ j, eastPairs (H j)) ∧ (∀ i, westPairs (V i)) ∧ signs H V

theorem zero (h : Rules H V) (p q : Node) :
    product (table H V) (table H V) p q=0 := by
  have s :
      product (table H V) (table H V) p q =
        (product (row H) (row H) p q + product (row H) (column V) p q) +
          (product (column V) (row H) p q + product (column V) (column V) p q) := by
    simp only [product,table,ShiftedHom.add_comp,ShiftedHom.comp_add,Finset.sum_add_distrib]
    abel
  rw [s,rowProduct H h.1,columnProduct V h.2.1,zero_add,add_zero,mixed H V h.2.2]

end
end KSLineMatrix