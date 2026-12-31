import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped ComplexConjugate
namespace KSElliptic
open Module

structure System (I V : Type) [Fintype I] [AddCommGroup V] [Module ℝ V] where
  entry : I → I → V →ₗ[ℝ] ℂ
  symm : ∀ i j v, entry i j v = entry j i v
  inj : ∀ i v, (∀ j, entry i j v = 0) → v = 0
  orth : ∀ i j, i ≠ j → ∀ v, ∑ k, entry i k v * conj (entry j k v) = 0

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]

/-- Only the local exclusion of triangles and squares is needed. -/
structure Tree (S : System I V) where
  P : Submodule ℝ V
  E : I → I → Prop
  symm : ∀ i j, E i j → E j i
  support : ∀ i j v, v ∈ P → S.entry i j v ≠ 0 → E i j
  forest : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → l ≠ i →
    E i j → E i k → E j l → E k l → False

namespace System
variable (S : System I V)

theorem polar (i j : I) (h : i ≠ j) (v w : V) :
    (∑ k, S.entry i k v * conj (S.entry j k w)) +
    (∑ k, S.entry i k w * conj (S.entry j k v)) = 0 := by
  have he := S.orth i j h (v+w)
  simp only [map_add,add_mul,mul_add,Finset.sum_add_distrib,
    S.orth i j h,zero_add,add_zero] at he
  rw [add_comm]
  exact he

end System

namespace Tree
variable {S : System I V} (T : Tree S)

theorem one (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (v : V) (hv : v ∈ T.P) (e : S.entry i j v ≠ 0) (f : S.entry i k v ≠ 0) :
    False := by
  classical
  have h := S.orth j k hjk v
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro l _ hl
    by_cases hu : S.entry j l v = 0
    · rw [hu,zero_mul]
    have hh : S.entry k l v = 0 := by
      by_contra hk
      exact T.forest i j k l hij hik hjk hl (T.support _ _ v hv e) (T.support _ _ v hv f)
        (T.support _ _ v hv hu) (T.support _ _ v hv hk)
    rw [hh,map_zero,mul_zero])] at h
  rw [S.symm j i v,S.symm k i v] at h
  exact mul_ne_zero e (by simpa using f) h

theorem neighbor [Nontrivial I] (i : I) :
    ∃ j, i ≠ j ∧ ∀ v ∈ T.P, ∀ k, k ≠ i → k ≠ j → S.entry i k v = 0 := by
  classical
  by_cases h : ∃ v ∈ T.P, ∃ j, i ≠ j ∧ S.entry i j v ≠ 0
  · obtain ⟨v,hv,j,hij,e⟩ := h
    refine ⟨j,hij,?_⟩
    intro w hw k hki hkj
    by_contra f
    have hvk : S.entry i k v = 0 := by
      by_contra hx
      exact T.one i j k hij hki.symm hkj.symm v hv e hx
    have hwj : S.entry i j w = 0 := by
      by_contra hx
      exact T.one i j k hij hki.symm hkj.symm w hw hx f
    exact T.one i j k hij hki.symm hkj.symm (v+w) (T.P.add_mem hv hw)
      (by simpa only [map_add,hwj,add_zero] using e)
      (by simpa only [map_add,hvk,zero_add] using f)
  · obtain ⟨j,hj⟩ := exists_ne i
    refine ⟨j,hj.symm,?_⟩
    intro v hv k hk _
    by_contra hx
    exact h ⟨v,hv,k,hk.symm,hx⟩

end Tree
end KSElliptic
