import KSFinalInterpolation

namespace KSFinal
noncomputable section
open Polynomial
namespace Forms

variable {K : Type*} [Field K] [CharZero K]

variable [DecidableEq K]

theorem even_card (a : K) : (evenRoots a).toFinset.card = 4 := by
  have hn : -(2*a) = 0-2*a := (zero_sub _).symm
  simp only [evenRoots,List.toFinset_cons,List.toFinset_nil,hn]
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem]
  all_goals norm_num [sub_left_inj]
  rw [hn,sub_left_inj]
  norm_num

theorem roots_at_negative : (rootsFor (-1:K)).toFinset.card = 4 := by
  have he : (rootsFor (-1:K)).toFinset = (evenRoots (-1:K)).toFinset := by
    ext x
    norm_num [rootsFor,evenRoots]
    tauto
  rw [he,even_card]

omit [DecidableEq K] in
theorem shifted (a c d : K) : c+2*a = d-2*a ↔ a = (d-c)/4 := by
  rw [eq_div_iff (by norm_num : (4:K) ≠ 0), ← sub_eq_zero]
  rw [show c+2*a-(d-2*a)=a*4-(d-c) by ring,sub_eq_zero]

omit [CharZero K] in
theorem base_subset (a : K) : (evenRoots a).toFinset ⊆ (rootsFor a).toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_append.mpr (.inl (List.mem_toFinset.mp hx)))

theorem few_roots (a : K) (h : (rootsFor a).toFinset.card ≤ 4) : a = -1 ∨ a = 1 := by
  have he := Finset.eq_of_subset_of_card_le (base_subset a) (by rw [even_card];exact h)
  have h1 : -12+2*a ∈ (evenRoots a).toFinset := by rw [he];simp [rootsFor]
  have h5 : 4+2*a ∈ (evenRoots a).toFinset := by rw [he];simp [rootsFor]
  rw [List.mem_toFinset] at h1 h5
  have hn : -(2*a) = 0-2*a := (zero_sub _).symm
  simp only [evenRoots,List.mem_cons,List.not_mem_nil,or_false,hn,shifted] at h1 h5
  norm_num at h1 h5
  rcases h1 with h|h|h|h
  · exact .inl h
  · exact .inr h
  · rw [h] at h5
    norm_num at h5
  · rw [h] at h5
    norm_num at h5

end Forms
end
end KSFinal
