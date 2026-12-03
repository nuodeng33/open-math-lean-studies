import Mathlib.Tactic

namespace MF25.TrigonalFinalNorms
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- The ordinary product rule in logarithmic form after splitting a finite
étale algebra. Used coefficient by coefficient in positive characteristic. -/
theorem logarithmic_product (g d : ι → F) (hg : ∀ i, g i ≠ 0) :
    (∑ i, d i * ∏ j ∈ Finset.univ.erase i, g j) / (∏ i,g i) =
      ∑ i, d i / g i := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.prod_erase_mul Finset.univ g hi
  rw [← hh]
  have hprod : ∏ j ∈ Finset.univ.erase i, g j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hg j
  field_simp

/-- Avoid division in the check that the first jet of the ratio is nonzero. -/
theorem terminal_ratio_varies :
    (42144*46467-51067*2600 : ZMod 65521) ≠ 0 := by decide

#print axioms logarithmic_product
#print axioms terminal_ratio_varies
end MF25.TrigonalFinalNorms
