import KSFullLineMatrixData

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

def product (A B : Slot X) (p q : Node) :=
  ∑ x, (A p x).comp (B x q) (show (1:ℤ)+1=2 by decide)

theorem rowProduct (h : ∀ j, eastPairs (H j)) (p q : Node) :
    product (row H) (row H) p q=0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  rw [product,Fintype.sum_prod_type]
  have t (r : Vertex) :
      (∑ s, (row H (i,j) (r,s)).comp (row H (r,s) (k,l)) (show (1:ℤ)+1=2 by decide)) =
        (row H (i,j) (r,j)).comp (row H (r,j) (k,l)) (show (1:ℤ)+1=2 by decide) := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    intro s _ e
    rw [dn H _ _ _ _ (Ne.symm e),ShiftedHom.zero_comp]
  simp_rw [t,rflRow]
  by_cases e : j=l
  · subst l
    simp_rw [rflRow]
    exact squareEast _ (h j) i k
  exact Finset.sum_eq_zero fun r _ => by rw [dn H _ _ _ _ e,ShiftedHom.comp_zero]

theorem columnProduct (h : ∀ i, westPairs (V i)) (p q : Node) :
    product (column V) (column V) p q=0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  rw [product,Fintype.sum_prod_type,Finset.sum_comm]
  have t (s : Vertex) :
      (∑ r, (column V (i,j) (r,s)).comp (column V (r,s) (k,l)) (show (1:ℤ)+1=2 by decide)) =
        (column V (i,j) (i,s)).comp (column V (i,s) (k,l)) (show (1:ℤ)+1=2 by decide) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    intro r _ e
    rw [up V _ _ _ _ (Ne.symm e),ShiftedHom.zero_comp]
  simp_rw [t,rflCol]
  by_cases e : i=k
  · subst k
    simp_rw [rflCol]
    exact squareWest _ (h i) j l
  exact Finset.sum_eq_zero fun s _ => by rw [up V _ _ _ _ e,ShiftedHom.comp_zero]

end
end KSLineMatrix