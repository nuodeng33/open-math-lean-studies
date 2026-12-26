module

public import TensorFrontiers.TR19.Grid.Approximation

/-!
# Positivity and range of the rational search

The denominator is strictly positive on the grid. Coordinate inputs already
detect a nonzero tensor, so the finite minimum is strictly positive even at
resolution one.
-/

@[expose] public section

set_option autoImplicit false

namespace TensorFrontiers.TR19

variable {d : ℕ} (n : Fin d → ℕ)

namespace Grid

private theorem sum_sq_pos {ι : Type} [Fintype ι] (z : ι → ℤ) (hz : z ≠ 0) :
    0 < ∑ i, (z i : ℚ) ^ 2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hi' : (z i : ℚ) ≠ 0 := by exact_mod_cast (show z i ≠ 0 from hi)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi'⟩

theorem denominator_pos {K : ℕ} {A : IntTensor n} {y : IntInputs n}
    (hA : A ∈ tensors n K) (hy : y ∈ inputs n K) :
    0 < (∑ a, (A a : ℚ) ^ 2) * ∏ i, ∑ j, (y i j : ℚ) ^ 2 :=
  mul_pos (sum_sq_pos A ((mem_tensors _ _ _).mp hA).1)
    (Finset.prod_pos fun i _ => sum_sq_pos (y i) (((mem_inputs _ _ _).mp hy).1 i))

private def coordinate (a : Index n) : IntInputs n :=
  fun i j => if j = a i then 1 else 0

private theorem mem_coordinate (K : ℕ) (hK : 1 ≤ K) (a : Index n) :
    coordinate n a ∈ inputs n K := by
  apply (mem_inputs n K _).mpr
  constructor
  · intro i
    apply Function.ne_iff.mpr
    exact ⟨a i, by simp [coordinate]⟩
  · intro i j
    by_cases h : j = a i
    · simpa [coordinate, h] using hK
    · simp [coordinate, h]

private theorem eval_coordinate (A : IntTensor n) (a : Index n) :
    (∑ b, (A b : ℚ) * ∏ i, (coordinate n a i (b i) : ℚ)) = A a := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [coordinate]
  · intro b _ hba
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hba
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [coordinate, hi]))

theorem exists_positive (K : ℕ) (hK : 1 ≤ K) {A : IntTensor n} (hA : A ∈ tensors n K) :
    ∃ y ∈ inputs n K, 0 < score n A y := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp ((mem_tensors n K _).mp hA).1
  have ha' : (A a : ℚ) ≠ 0 := by exact_mod_cast (show A a ≠ 0 from ha)
  have hy := mem_coordinate n K hK a
  refine ⟨_, hy, div_pos ?_ (denominator_pos n hA hy)⟩
  rw [eval_coordinate]
  exact sq_pos_of_ne_zero ha'

end Grid

open Grid

/-- Every positive resolution gives a positive rational value at most one. -/
theorem gK_bounds (hn : ∀ i, 0 < n i) (K : ℕ) (hK : 1 ≤ K) :
    0 < gK n K ∧ gK n K ≤ 1 := by
  obtain ⟨A,hA,hmin⟩ := exists_tensor_le n K (tensors_nonempty n hn K hK)
  obtain ⟨x,hx,hpos⟩ := exists_positive n K hK hA
  obtain ⟨y,hy,hge⟩ := exists_input_ge n K hA (inputs_nonempty n hn K hK)
  refine ⟨hpos.trans_le (hmin x hx), hge.trans ?_⟩
  rw [← Rat.cast_le (K := ℝ), Rat.cast_one, score_eq]
  exact (contract_sq_le_frobSq n _ _ (inputs_unit n hy)).trans_eq (tensor_unit n hA)

end TensorFrontiers.TR19
