import ReselectMin

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}

namespace Family

theorem upper (h : Family A Q L D) (hn : Q ≤ n) :
    (cheapest A n:ℝ) ≤ best A n*n := by
  obtain ⟨f,hf,hf'⟩ := h.winner hn
  have hz := h.cap _ hn _ hf 0 (Nat.zero_le _)
  rw [hf']
  exact (Nat.cast_le.mpr (cheap_le hf)).trans (bill_le f n (by simpa using hz))

theorem lower (h : Family A Q L D) (hn : Q ≤ n) {i : ℕ} (hi : i+L ≤ n+1) :
    best A n*i ≤ (cheapest A n:ℝ) := by
  obtain ⟨f,hf,hc⟩ := h.paid hn
  obtain ⟨j,_,hj,hj',he⟩ := h.late _ hn _ hf
  have ht : f j ≤ bill f n := le_sup (mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₀ := mul_le_mul (best_le hf) (Nat.cast_le.mpr (show i ≤ j by omega))
    (Nat.cast_nonneg _) (rate_nn f n)
  rw [he] at h₀
  exact h₀.trans (Nat.cast_le.mpr (ht.trans_eq hc.symm))

theorem increasing (h : Family A Q L D) (hn : Q ≤ n) (hp : 0 < cheapest A Q) :
    cheapest A n < cheapest A (n+L) := by
  have hr : 0 < best A Q := by
    by_contra! h'
    have hi := (h.upper le_rfl).trans (mul_nonpos_of_nonpos_of_nonneg h' (Nat.cast_nonneg _))
    exact (Nat.cast_pos.mpr hp).not_ge hi
  have hx := hr.trans_le (h.mono le_rfl hn)
  have hx' := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hx
  have hu := mul_le_mul_of_nonneg_right (h.mono hn (Nat.le_add_right n L)) (Nat.cast_nonneg (n+1))
  have hl := h.lower (n := n+L) (i := n+1) (by omega) (by omega)
  exact (Nat.cast_lt (α := ℝ)).mp (((h.upper hn).trans_lt hx').trans_le (hu.trans hl))

end Family


end Reselection
end
