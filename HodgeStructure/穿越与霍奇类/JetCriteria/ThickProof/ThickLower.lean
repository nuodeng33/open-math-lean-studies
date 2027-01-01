import ThickUpper

/-! Lower estimate from a finite scheme of length S on a general flag. -/
namespace ThickLower
open Finset

theorem slide (x j k : ℕ) :
    (x+j+(k+1)).choose (k+1) ≤
      j * (x+j+k).choose k + (x+(k+1)).choose (k+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x+(j+1)+(k+1) = x+j+(k+1)+1 by omega,
        Nat.choose_succ_succ, Nat.succ_mul]
    have hl := Nat.mul_le_mul_left j
      (Nat.choose_le_choose k (show x+j+k ≤ x+(j+1)+k by omega))
    rw [show x+j+(k+1) = x+(j+1)+k by omega]
    rw [show x+j+(k+1) = x+(j+1)+k by omega] at ih
    change ((x+(j+1)+k).choose k + (x+(j+1)+k).choose (k+1) ≤ _)
    omega

theorem single {a j k : ℕ} (hj : 4*(k+1)*j ≤ a) :
    3 * (a+(k+1)).choose (k+1) ≤ 4 * (a-j+(k+1)).choose (k+1) := by
  have hja : j ≤ a := (Nat.le_mul_of_pos_left j (by omega)).trans hj
  have eq : (a+(k+1)) * (a+k).choose k =
      (a+(k+1)).choose (k+1) * (k+1) := by
    rw [← Nat.add_assoc]; exact Nat.add_one_mul_choose_eq _ _
  have bound : 4*(j*(a+k).choose k) ≤ (a+(k+1)).choose (k+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+(k+1) by omega)
    calc
      _ = 4*j*((a+(k+1)) * (a+k).choose k) := by ring
      _ = (4*(k+1)*j)*(a+(k+1)).choose (k+1) := by rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hh := slide (a-j) j k
  rw [Nat.sub_add_cancel hja] at hh
  omega

theorem total {a k J H : ℕ}
    (near : ∀ i, i < J → 4*(k+1)*i ≤ a)
    (low : (∑ i ∈ range J, (a-i+(k+1)).choose (k+1)) ≤ H) :
    3 * J * (a+(k+1)).choose (k+1) ≤ 4 * H := by
  calc
    _ = ∑ _ ∈ range J, 3 * (a+(k+1)).choose (k+1) := by simp; ring
    _ ≤ ∑ i ∈ range J, 4 * (a-i+(k+1)).choose (k+1) :=
      sum_le_sum fun i hi => single (near i (mem_range.mp hi))
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ low

end ThickLower
