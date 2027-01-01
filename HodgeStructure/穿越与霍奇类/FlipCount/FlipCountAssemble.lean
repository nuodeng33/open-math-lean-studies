import FlipCountSubset

namespace FlipCount

open Finset Polynomial

variable {ι : Type*} [DecidableEq ι]

theorem by_size (s t : Finset ι) (j : ℕ) :
    (gen s t).coeff j = ∑ u ∈ powersetCard j s, (-1:ℤ)^(u ∩ t).card := by
  rw [gen,prod_one_add,finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  exact sum_congr rfl (fun u _ => signed_term u t j)

theorem by_sign {s t : Finset ι} (ht : t ⊆ s) :
    gen s t = (1+X)^(s.card-t.card) * (1-X)^t.card := by
  unfold gen
  rw [← prod_sdiff ht]
  have h1 : (∏ i ∈ s \ t, (1 + C (sg t i)*X)) =
      ∏ _i ∈ s \ t, (1+X : ℤ[X]) := by
    refine prod_congr rfl ?_
    intro i hi
    simp [sg,(mem_sdiff.mp hi).2]
  have h2 : (∏ i ∈ t, (1+C (sg t i)*X)) = ∏ _i ∈ t, (1-X : ℤ[X]) := by
    refine prod_congr rfl ?_
    intro i hi
    simp [sg,hi,sub_eq_add_neg]
  rw [h1,h2,prod_const,prod_const,card_sdiff_of_subset ht]

end FlipCount
