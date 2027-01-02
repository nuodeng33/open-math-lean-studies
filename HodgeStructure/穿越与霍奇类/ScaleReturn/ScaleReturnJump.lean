import ScaleReturnSelect

namespace ScaleReturn

open MeasureTheory Set
open scoped Classical

theorem plateau {a : ℕ → ℕ} {m : ℕ}
    (h : ∀ j ≤ m, a j ≤ a (j + 1)) (ht : a (m + 1) ≤ m) :
    ∃ j ≤ m, a j = a (j+1) := by
  by_contra he
  push Not at he
  have hg (j : ℕ) (hj : j ≤ m + 1) : j ≤ a j := by
    induction j with
    | zero => omega
    | succ i ih =>
      have ha := h i (by omega)
      have hn := he i (by omega)
      have hb := ih (by omega)
      omega
  have := hg (m+1) le_rfl
  omega

theorem also_below {a : ℕ → ℕ} {m : ℕ}
    (h : Monotone a) (ht : a (m + 1) ≤ m) :
    ∃ j ≤ m, a j = a (j+1) ∧ a j ≤ m := by
  obtain ⟨i,hi,he⟩ := plateau (fun j _ => h (Nat.le_succ j)) ht
  exact ⟨i,hi,he,(h (by omega : i ≤ m+1)).trans ht⟩

end ScaleReturn
