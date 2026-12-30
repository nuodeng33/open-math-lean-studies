import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import ReuseOrbit

open Polynomial Module
namespace Reuse
open scoped Classical

variable {K J : Type*} [Field K] [Fintype J]

theorem count_roots {f : K[X]} {x : J → K} (inj : Function.Injective x)
    (mon : f.Monic) (root : ∀ j, f.eval (x j) = 0) :
    Fintype.card J ≤ f.natDegree := by
  have h : Finset.univ.image x ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots mon.ne_zero).mpr (root j))
  have e := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at e
  exact e.trans (f.roots.toFinset_card_le.trans (card_roots' f))

theorem independent_of_readers {V : Type*} [AddCommGroup V] [Module K V]
    (x : J → V) (read : J → Module.Dual K V)
    (hit : ∀ i, read i (x i) = 1)
    (miss : ∀ i j, i ≠ j → read i (x j) = 0) :
    LinearIndependent K x := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have t := congrArg (read i) h
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at t
  · simpa [hit i] using t
  · intro j _ hji
    simp [miss i j hji.symm]

end Reuse
