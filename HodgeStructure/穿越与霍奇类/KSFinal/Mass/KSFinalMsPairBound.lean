import KSFinalMsCounts

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def disparity (i j : I) (x : Tensors I n) :=
  ∑ t, |(occurrences t j:ℚ)-(occurrences t i:ℚ)| * (x t)^2

theorem imbalance (i j : I) (x : Tensors I n) :
    disparity i j x=
      size (move i j (mask i j x)) - size (move j i (mask i j x)) +
      (size (move j i (x-mask i j x)) - size (move i j (x-mask i j x))) := by
  rw [difference,difference,disparity,dot,dot,dot,dot,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [diagonal,Pi.sub_apply,mask]
  by_cases h : occurrences t i≤occurrences t j
  · have he : (0:ℚ) ≤ (occurrences t j:ℚ) - (occurrences t i:ℚ) :=
      sub_nonneg.mpr (by exact_mod_cast h)
    rw [ite_eq_left h,abs_of_nonneg he]
    ring
  have he : (occurrences t j:ℚ) - (occurrences t i:ℚ) < 0 :=
    sub_neg.mpr (by exact_mod_cast lt_of_not_ge h)
  rw [ite_eq_right h,abs_of_neg he]
  ring

theorem excess (i j : I) (x : Tensors I n) :
    size (move i j x)+size (move j i x) =
      disparity i j x + 2*(size (move j i (mask i j x)) + size (move i j (x-mask i j x))) := by
  rw [move_split i j i j x,move_split j i i j x,imbalance]
  ring

def pairTerm (t : Index I n) (i j : I) : ℚ :=
  |(occurrences t j:ℚ)-(occurrences t i:ℚ)| +
    if i=j then 2*(occurrences t i:ℚ)^2 else 0

theorem pair_bound (i j : I) (x : Tensors I n) :
    ∑ t, pairTerm t i j * x t ^2 ≤ size (move i j x)+size (move j i x) := by
  by_cases h : i=j
  · subst j
    rw [size,dot,← Finset.sum_add_distrib]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t _
    rw [pairTerm,sub_self,abs_zero,ite_eq_left rfl,diagonal]
    ring
  simp only [pairTerm,ite_eq_right h,add_zero]
  rw [excess]
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (add_nonneg (size_nonneg _) (size_nonneg _)))

end Mass
end
end KSFinal
