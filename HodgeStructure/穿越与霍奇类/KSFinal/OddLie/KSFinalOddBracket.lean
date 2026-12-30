import KSFinalOddToggle

namespace KSFinal
noncomputable section
namespace OddLie


variable {I A : Type*} [Ring A] [Algebra ℚ A]
    (F : Family ℚ I A)

def lieClosed (Q : Submodule ℚ A) := ∀ x∈Q, ∀ y∈Q, x*y-y*x∈Q

def stable (Q : Submodule ℚ A) :=
  ∀ i k, i≠k → ∀ x∈Q, F.E i*F.E k*x-x*(F.E i*F.E k)∈Q

variable [DecidableEq I] [Fintype I]

theorem commute_word (s t : Finset I) (ht : t.card%2=0) :
    (F.word s).val * (F.word t).val =
      (-1:ℚ)^(s∩t).card • ((F.word t).val * (F.word s).val) := by
  let w := fun i => if i∈t then (-1:ℚ) else 1
  have hw (i) : F.τ i (F.word t).val=w i • (F.word t).val := by
    rw [F.word_sign,Family.label,ite_eq_left ht]
    unfold w
    split <;> simp
  have he := F.move_letters _ _ hw s.toList
  have hh : (s.toList.map w).prod = (-1:ℚ)^(s∩t).card := by
    rw [Finset.prod_map_toList]
    unfold w
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.prod_const]
  rw [hh] at he
  exact he

theorem bracket_word (s t : Finset I) (ht : t.card%2=0) (h : (s∩t).card%2=1) :
    propEq ((F.word s).val * (F.word t).val - (F.word t).val * (F.word s).val)
      (F.word (toggle s t)).val := by
  have he := commute_word F s t ht
  have hp : (-1:ℚ)^(s∩t).card = -1 := (Nat.odd_iff.mpr h).neg_one_pow
  rw [hp,neg_one_smul] at he
  have he' := (neg_eq_iff_eq_neg.mpr he).symm
  rw [he',sub_neg_eq_add,← two_smul ℚ]
  exact propEq.trans ⟨2,by norm_num,rfl⟩ (toggle_word F s t)

theorem bracket_closed {Q : Submodule ℚ A} (hq : lieClosed Q)
    {s t : Finset I} (ht : t.card%2=0) (h : (s∩t).card%2=1)
    (hsq : (F.word s).val∈Q) (htq : (F.word t).val∈Q) :
    (F.word (toggle s t)).val∈Q :=
  ((bracket_word F s t ht h).mem Q).mp (hq _ hsq _ htq)

end OddLie
end
end KSFinal
