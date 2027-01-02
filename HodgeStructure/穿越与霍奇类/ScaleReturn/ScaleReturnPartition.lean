import ScaleReturnFreeze

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem component_plateau (a : ι → ℕ → ℕ) (ha : ∀ i, Monotone (a i)) {j : ℕ}
    (he : (∑ i, a i j) = ∑ i, a i (j+1)) :
    ∀ i, a i j = a i (j+1) := by
  intro i
  by_contra hn
  have hl : a i j < a i (j+1) := lt_of_le_of_ne (ha i (Nat.le_succ j)) hn
  have ht := Finset.sum_lt_sum (s := Finset.univ)
    (fun r _ => ha r (Nat.le_succ j)) ⟨i,Finset.mem_univ _,hl⟩
  exact ht.ne he

theorem total_mono (a : ι → ℕ → ℕ) (ha : ∀ i, Monotone (a i)) :
    Monotone fun j => ∑ i, a i j :=
  fun _ _ h => Finset.sum_le_sum (fun r _ => ha r h)

end ScaleReturn
