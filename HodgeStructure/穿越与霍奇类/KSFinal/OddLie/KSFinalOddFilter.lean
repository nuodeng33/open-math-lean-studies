import KSFinalOddBracket

namespace KSFinal
noncomputable section
namespace OddLie






variable {X I : Type*} [AddCommGroup X] [Module ℚ X] [DecidableEq I]
  (T : I → Module.End ℚ X)


def signs (s : Finset I) (x : X) := ∀ i, T i x=if i∈s then -x else x

def chooseSign (s : Finset I) (i : I) :=
  (2:ℚ)⁻¹ • (1+(if i∈s then -T i else T i))

theorem choose_val (s t : Finset I) (i : I) (x : X) (hx : signs T t x) :
    chooseSign T s i x=if (i∈s ↔ i∈t) then x else 0 := by
  rw [chooseSign,LinearMap.smul_apply,LinearMap.add_apply,one_apply_eq_self]
  by_cases h : i∈s <;> by_cases k : i∈t <;> simp [h,k,hx i] <;>
    rw [← two_smul ℚ,smul_inv_smul₀ (by norm_num : (2:ℚ)≠0)]

def along (s : Finset I) (l : List I) := (l.map (chooseSign T s)).prod

theorem along_cons (s : Finset I) (i : I) (l : List I) (x : X) :
    along T s (i::l) x=chooseSign T s i (along T s l x) := by
  rw [along,List.map_cons,List.prod_cons]
  rfl

open scoped Classical in
theorem along_val (s t : Finset I) (l : List I) (x : X) (hx : signs T t x) :
    along T s l x=if (∀ i∈l, i∈s ↔ i∈t) then x else 0 := by
  induction l with
  | nil => simp [along]
  | cons i l ih =>
    rw [along_cons,ih]
    by_cases h : ∀ j∈l, j∈s ↔ j∈t
    · rw [ite_eq_left h,choose_val T s t i x hx]
      by_cases ht : i∈s ↔ i∈t
      · rw [ite_eq_left ht,ite_eq_left]
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hh
        · exact ht
        exact h _ hh
      rw [ite_eq_right ht,ite_eq_right]
      exact fun hh => ht (hh i List.mem_cons_self)
    rw [ite_eq_right h,map_zero,ite_eq_right]
    exact fun H => h (fun j hj => H j (List.mem_cons_of_mem _ hj))

variable [Fintype I]

def part (s : Finset I) := along T s Finset.univ.toList

theorem part_eigen (s t : Finset I) (x : X) (hx : signs T t x) :
    part T s x=if s=t then x else 0 := by
  rw [part,along_val T s t _ x hx]
  by_cases h : s=t
  · subst t;simp
  rw [ite_eq_right h,ite_eq_right]
  intro he
  exact h (Finset.ext (fun i => he _ (Finset.mem_toList.mpr (Finset.mem_univ i))))


omit [Fintype I] in
theorem along_mem (Q : Submodule ℚ X) (hq : ∀ i x, x∈Q → T i x∈Q)
    (s : Finset I) (l : List I) (x : X) (hx : x∈Q) : along T s l x∈Q := by
  induction l with
  | nil => simpa [along] using hx
  | cons i l ih =>
    rw [along_cons,chooseSign,LinearMap.smul_apply,LinearMap.add_apply,one_apply_eq_self]
    apply Q.smul_mem
    apply Q.add_mem ih
    split
    · rw [LinearMap.neg_apply];exact Q.neg_mem (hq i _ ih)
    exact hq i _ ih

theorem part_mem (Q : Submodule ℚ X) (hq : ∀ i x, x∈Q → T i x∈Q)
    (s : Finset I) (x : X) (hx : x∈Q) : part T s x∈Q :=
  along_mem T Q hq s _ x hx

end OddLie
end
end KSFinal
