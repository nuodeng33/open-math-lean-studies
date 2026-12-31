import PunctureColumns
import Mathlib.Tactic.Abel

namespace Puncture

variable {G : Type*} [AddCommGroup G]

/-- With c k = (-h)^k γ_k, corrected row k is c k minus c (k+1).
The final coefficient above the projective bundle range vanishes. -/
def rows (c : ℕ → G) (k : ℕ) : G := c k - c (k+1)

theorem sum_rows (c : ℕ → G) (m : ℕ) :
    ∑ k ∈ Finset.range m, rows c k = c 0 - c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,rows]
    abel

theorem inverse_rows (c : ℕ → G) (m : ℕ) (h : c m = 0) :
    ∑ k ∈ Finset.range m, rows c k = c 0 := by
  rw [sum_rows,h,sub_zero]

theorem recovered_in (S : AddSubgroup G) (c : ℕ → G) (m : ℕ)
    (h : c m = 0) (r : ∀ k < m, rows c k ∈ S) : c 0 ∈ S := by
  rw [← inverse_rows c m h]
  exact S.sum_mem fun k hk => r k (Finset.mem_range.mp hk)

variable {R : Type*} [CommRing R] [Module R G]

def measured (h : R) (γ : ℕ → G) (k : ℕ) : G :=
  (-h)^k • (γ k + h • γ (k+1))

theorem measure_eq (h : R) (γ : ℕ → G) (k : ℕ) :
    measured h γ k = rows (fun i => (-h)^i • γ i) k := by
  simp only [measured,rows,smul_add,pow_succ,mul_smul,neg_smul,smul_neg,sub_neg_eq_add]

theorem constants (h : R) (γ : ℕ → G) (m : ℕ) (top : γ m = 0) :
    ∑ k ∈ Finset.range m, measured h γ k = γ 0 := by
  simp_rw [measure_eq]
  rw [inverse_rows _ _ (by simp [top]),pow_zero,one_smul]

theorem support_bound (S : AddSubgroup G) (h : R) (γ : ℕ → G)
    (m : ℕ) (top : γ m = 0) (r : ∀ k < m, measured h γ k ∈ S) :
    γ 0 ∈ S := by
  have hc : (fun i => (-h)^i • γ i) m = 0 := by simp [top]
  have hs := recovered_in S _ m hc (fun k hk => (measure_eq h γ k) ▸ r k hk)
  simpa using hs

theorem slice_dimension (b a k w : ℕ) (hk : k < a) (h : w ≤ a + b)
    (rest : ℕ) (hr : rest ≤ w - (a-1-k)) :
    rest - k ≤ b + 1 := by omega

end Puncture
