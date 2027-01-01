import Mathlib.Algebra.Order.Archimedean.Basic
import PowerSlotsOffset

namespace PowerSlots

variable {ι : Type} [Fintype ι]

theorem expand_gap (a b : ι → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, b i < N * a i := by
  let r (i : ι) := |b i / a i|
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ i, r i)
  have h : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : (0 : ℚ) < N := lt_of_le_of_lt h hN
  refine ⟨N, by exact_mod_cast h0, fun i => ?_⟩
  refine (div_lt_iff₀ (ha i)).mp ?_
  refine lt_of_le_of_lt ?_ hN
  exact le_trans (le_abs_self _) (Finset.single_le_sum
    (f := r) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

abbrev Slot (p : ℕ) := Fin p ⊕ Fin p

variable {p : ℕ}

def positions (M : ℕ) : Slot p → ℕ :=
  Sum.elim (fun i => i.val + 1) (fun i => M * (i.val + 1))

def axis (M : ℕ) (i : Slot p) : ℚ := (positions M i : ℚ)

theorem split_moment (M : ℕ) (a b : Fin p → ℚ) (j : ℕ) :
    moment (axis M) (Sum.elim a b) j = moment small a j + moment (large M) b j := by
  unfold moment
  rw [Fintype.sum_sum_type]
  simp [small,large,axis,positions]

theorem zero_left (M : ℕ) (b : Fin p → ℚ) (j : ℕ) :
    coef p (axis M) (Sum.elim b (fun _ => 0)) j = coef p small b j := by
  unfold coef
  rw [split_moment]
  simp [moment]

theorem scale_start (a : Fin p → ℚ) {M : ℕ} (hM : 0 < M) :
    coef p (large M) (fun i => a i / M) 1 = coef p small a 1 := by
  unfold coef moment
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold large
  simp only [pow_one]
  field_simp

end PowerSlots
