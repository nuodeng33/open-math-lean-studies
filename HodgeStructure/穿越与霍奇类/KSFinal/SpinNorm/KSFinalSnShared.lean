import KSFinalSnSparse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace KSFinal
namespace SpinNorm

/-- Finite simultaneous nonvanishing on integral points, from possibly
different witnesses after coefficient extension. -/
theorem shared {K I U : Type*} [CommRing K] [IsDomain K] [CharZero K]
    [Fintype I] (P : I → MvPolynomial U K)
    (h : ∀ i, ∃ x : U → K, MvPolynomial.eval x (P i) ≠ 0) :
    ∃ c : U → ℤ, ∀ i, MvPolynomial.eval (fun j => (c j : K)) (P i) ≠ 0 := by
  classical
  have he : (∏ i, P i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i _
    obtain ⟨x,hx⟩ := h i
    intro hp
    exact hx (by rw [hp,map_zero])
  let f : ℤ → K := fun z => (z : K)
  have inf : (Set.range f).Infinite := Set.infinite_range_of_injective
    (show Function.Injective f from Int.cast_injective)
  by_contra! hf
  apply he
  refine MvPolynomial.funext_set (fun _ => Set.range f) (fun _ => inf) ?_
  intro x hx
  have hx' (i : U) : ∃ z : ℤ, (z : K) = x i := hx i (Set.mem_univ _)
  choose c hc using hx'
  obtain ⟨i,hi⟩ := hf c
  have hh : (fun j => (c j : K)) = x := funext hc
  rw [hh] at hi
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

end SpinNorm
end KSFinal
