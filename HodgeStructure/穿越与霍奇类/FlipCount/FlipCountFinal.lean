import FlipCountDouble

namespace FlipCount

open Finset Polynomial

variable {ι : Type*} [DecidableEq ι]

theorem all_signed_sums {s : Finset ι} (hs : s.card = 145) (t : Finset ι)
    (ht : t ⊆ s) : (∑ u ∈ powersetCard 124 s, (-1:ℤ)^(u ∩ t).card) ≠ 0 := by
  intro h
  exact comparison hs ht (by rw [h,mul_zero])

theorem fin_145 (t : Finset (Fin 145)) :
    (∑ u ∈ powersetCard 124 univ, (-1:ℤ)^(u ∩ t).card) ≠ 0 :=
  all_signed_sums (by simp) t (subset_univ _)

end FlipCount
