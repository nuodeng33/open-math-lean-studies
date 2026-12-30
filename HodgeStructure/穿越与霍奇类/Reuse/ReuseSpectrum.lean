import ReuseSimultaneous
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] [Fintype J]

theorem spectral_price (u : End K V) (f : J → End K V)
    {v : V} (hv : v ≠ 0) {b : J → K} (inj : Function.Injective b)
    (h : ∀ i, f i v = b i • v) (eq : ∀ i, (f i).charpoly = u.charpoly) :
    Fintype.card J ≤ finrank K V := by
  rw [← LinearMap.charpoly_natDegree u]
  apply count_roots inj u.charpoly_monic
  intro i
  rw [← eq i]
  change (f i).charpoly.IsRoot (b i)
  apply ((f i).hasEigenvalue_iff_isRoot_charpoly _).mp
  exact End.hasEigenvalue_of_hasEigenvector (x := v)
    ⟨End.mem_eigenspace_iff.mpr (h i), hv⟩

theorem sharp {U : Type*} [AddCommGroup U] [Module K U]
    {x : J → U} {mark : Dual K U} (hm : ∀ i, mark (x i) = 1)
    (ix : Function.Injective x)
    (u : End K V) (f : J → End K V)
    {v : V} (hv : v ≠ 0) {b : J → K} (inj : Function.Injective b)
    (h : ∀ i, f i v = b i • v) (eq : ∀ i, (f i).charpoly = u.charpoly) :
    finrank K (hull K (encode K x)) ≤ finrank K V :=
  (width hm ix).le.trans (spectral_price u f hv inj h eq)

end Reuse
end
