import KSFinalRoots

namespace KSFinal
noncomputable section
open Polynomial
namespace Forms

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem eval_filter (a : K) (l : List K) : (filterPoly l).eval a = filterValue a l := by
  induction l with
  | nil => simp [filterPoly,filterValue]
  | cons b l ih =>
    change ((Polynomial.X-C b)*filterPoly l).eval a = (a-b)*filterValue a l
    rw [eval_mul, eval_sub, eval_X,eval_C,ih]

variable [DecidableEq K]

omit [CharZero K] in
theorem interpolation_upper (z : K) (l : List K) (hz : z ∉ l) :
    ∃ p : Polynomial K,
      (p.eval z = 1 ∧ ∀ t ∈ l, p.eval t = 0) ∧ p.natDegree = l.toFinset.card := by
  let r := l.toFinset.toList
  have he (t : K) : t ∈ r ↔ t ∈ l := by simp [r]
  have hn := filter_ne z r (fun h => hz ((he z).mp h))
  refine ⟨C (filterValue z r)⁻¹ * filterPoly r,⟨?_,?_⟩,?_⟩
  · rw [eval_mul,eval_C,eval_filter,inv_mul_cancel₀ hn]
  · intro t ht
    rw [eval_mul,eval_C,eval_filter,filter_zero t r ((he _).mpr ht),mul_zero]
  · rw [natDegree_C_mul (inv_ne_zero hn),filter_degree]
    exact Finset.length_toList _

omit [CharZero K] in
theorem interpolation_lower (z : K) (l : List K) (p : Polynomial K)
    (h : p.eval z = 1 ∧ ∀ t ∈ l, p.eval t = 0) : l.toFinset.card ≤ p.natDegree := by
  by_contra hh
  have hz := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (Subtype.val_injective (p := fun x => x ∈ l.toFinset))
    (fun i => h.2 _ (List.mem_toFinset.mp i.property))
    (by rw [Fintype.card_coe];omega)
  have he := h.1
  rw [hz,eval_zero] at he
  exact zero_ne_one he

omit [DecidableEq K] in
theorem collisions (a : K) :
    44+2*a ∈ rootsFor a ↔ a = -15 ∨ a = -13 ∨ a = -11 ∨ a = -9 ∨ a = 1 := by
  simp only [rootsFor,evenRoots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  have h0 : 44+2*a = -16-2*a ↔ a = -15 := by
    rw [← sub_eq_zero,show 44+2*a-(-16-2*a) = 4*(a- -15) by ring,mul_eq_zero,sub_eq_zero]
    norm_num
  have h2 : 44+2*a = -8-2*a ↔ a = -13 := by
    rw [← sub_eq_zero,show 44+2*a-(-8-2*a) = 4*(a- -13) by ring,mul_eq_zero,sub_eq_zero]
    norm_num
  have h4 : 44+2*a = -(2*a) ↔ a = -11 := by
    rw [← sub_eq_zero,show 44+2*a- -(2*a) = 4*(a- -11) by ring,mul_eq_zero,sub_eq_zero]
    norm_num
  have h6 : 44+2*a = 8-2*a ↔ a = -9 := by
    rw [← sub_eq_zero,show 44+2*a-(8-2*a) = 4*(a- -9) by ring,mul_eq_zero,sub_eq_zero]
    norm_num
  have h8 : 44+2*a = 16+30*a ↔ a = 1 := by
    rw [← sub_eq_zero,show 44+2*a-(16+30*a) = -28*(a-1) by ring,mul_eq_zero,sub_eq_zero]
    norm_num
  rw [h0,h2,h4,h6,h8]
  norm_num [or_assoc]

end Forms
end
end KSFinal
