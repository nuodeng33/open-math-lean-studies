import TwinRowsUnique

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

variable [Fintype P]

theorem unblocked (ha : valid f a) {p : P} (hp : f p ≠ 0) (hn : alone f p)
    (v : H) (hv : f p v = 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ y, allowed f a (y+t • v) ∧
      allowed f a (y+t • (-v)) ∧
      ∀ i, Int.fract (read f a (y+t • v) i) - Int.fract (read f a (y+t • (-v)) i)
        = (2*t)* f i v - (if i = p then 1 else 0) := by
  let S := univ.erase p
  obtain ⟨y,hp0,hg⟩ := avoid f a ha hp hn S (notMem_erase _ _)
  obtain ⟨t,ht,ht',h⟩ := small_time ((eventually_all_finite S.finite_toSet).mpr
    (fun i hi => regular_jump f a y v i (hg i hi)))
  have hs := single_jump f a y v p hp0 hv t ht ht'
  refine ⟨t,ht,ht',y,?_,?_,?_⟩

  · intro i
    by_cases e : i = p
    · exact e.symm ▸ hs.1
    · exact (h i (mem_erase.mpr ⟨e,mem_univ _⟩)).1
  · intro i
    by_cases e : i = p
    · exact e.symm ▸ hs.2.1
    · exact (h i (mem_erase.mpr ⟨e,mem_univ _⟩)).2.1
  · intro i
    by_cases e : i = p
    · subst i
      rw [ite_eq_left rfl]
      exact hs.2.2
    · rw [ite_eq_right e,sub_zero]
      exact (h i (mem_erase.mpr ⟨e,mem_univ _⟩)).2.2

end TwinRows
