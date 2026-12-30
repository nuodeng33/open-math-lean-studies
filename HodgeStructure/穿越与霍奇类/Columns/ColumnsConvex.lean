import ColumnsRow

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

theorem intro_head (g : valid m (q::u)) : m ≤ q ∧ valid m u :=
  ⟨g _ List.mem_cons_self,fun x hx => g x (List.mem_cons_of_mem q hx)⟩

theorem slope_step (q j : ℕ) (u : List ℕ) :
    gap (q::u) j - gap (q::u) (j+1) =
      ((q:ℤ)-j-2)*(gap u j - gap u (j+1)) +
        j*(gap u (j-1)-gap u j) := by
  rw [gap_step,gap_step,Nat.succ_sub_one,Nat.cast_succ]
  ring

theorem convex (g : valid m u) (i : ℕ) (s : i+2 ≤ m) :
    gap u (i+1) ≤ gap u i := by
  induction u generalizing i with
  | nil => cases i <;> simp [gap,p]
  | cons q u ih =>
    obtain ⟨a,b⟩ := intro_head g
    rw [←sub_nonneg,slope_step]
    apply add_nonneg
    · exact mul_nonneg (by omega) (sub_nonneg.mpr (ih b i s))
    · apply mul_nonneg (by omega)
      by_cases h : i = 0
      · simp [h]
      have r := ih b (i-1) (by omega)
      rw [show i-1+1=i by omega] at r
      exact sub_nonneg.mpr r

end Columns
