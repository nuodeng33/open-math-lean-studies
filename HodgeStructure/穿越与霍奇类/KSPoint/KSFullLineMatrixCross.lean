import KSFullLineMatrixPure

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

theorem rowColumn (i j k l : Vertex) :
    product (row H) (column V) (i,j) (k,l) =
      (east (H j) i k).comp (west (V k) j l) (show (1:ℤ)+1=2 by decide) := by
  rw [product,Finset.sum_eq_single_of_mem (k,j) (Finset.mem_univ _)]
  · rw [rflRow,rflCol]
  rintro ⟨r,s⟩ _ e
  by_cases a : j=s
  · have t : r≠k := fun w => e (Prod.ext w a.symm)
    rw [up V _ _ _ _ t,ShiftedHom.comp_zero]
  rw [dn H _ _ _ _ a,ShiftedHom.zero_comp]

theorem columnRow (i j k l : Vertex) :
    product (column V) (row H) (i,j) (k,l) =
      (west (V i) j l).comp (east (H l) i k) (show (1:ℤ)+1=2 by decide) := by
  rw [product,Finset.sum_eq_single_of_mem (i,l) (Finset.mem_univ _)]
  · rw [rflCol,rflRow]
  rintro ⟨r,s⟩ _ e
  by_cases a : i=r
  · have t : s≠l := fun w => e (Prod.ext a.symm w)
    rw [dn H _ _ _ _ t,ShiftedHom.comp_zero]
  rw [up V _ _ _ _ a,ShiftedHom.zero_comp]

def signs :=
  ∀ a b : Edge, chain (H (dst b) a) (V (dst a) b) (V (src a) b) (H (src b) a)

end
end KSLineMatrix