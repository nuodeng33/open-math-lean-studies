import QuietMixed

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

def code (M : ℤ) (d : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, d i * M^i

theorem peel (M : ℤ) (d : ℕ → ℤ) (n : ℕ) :
    code M d (n+1) = d 0 + M * code M (fun i => d (i+1)) n := by
  unfold code
  rw [Finset.sum_range_succ',pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem safeCode (M : ℤ) (hM : 0 < M) (d : ℕ → ℤ) (n : ℕ)
    (h0 : code M d n = 0) (h : ∀ i, i<n → |d i| < M) :
    ∀ i, i < n → d i = 0 := by
  induction n generalizing d with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [peel] at h0
    have he : d 0 = -(M * code M (fun i => d (i+1)) n) := eq_neg_of_add_eq_zero_left h0
    have hv : M ∣ d 0 := by rw [he]; exact dvd_neg.mpr (dvd_mul_right _ _)
    have hab : M ∣ |d 0| := by
      rcases le_total (d 0) 0 with he|he
      · rw [abs_of_nonpos he]; exact dvd_neg.mpr hv
      · rwa [abs_of_nonneg he]
    have hd : d 0 = 0 := by
      by_contra hn
      have hm : M ≤ |d 0| := Int.le_of_dvd (abs_pos.mpr hn) hab
      exact (h 0 (by omega)).not_ge hm
    rw [hd,zero_add] at h0
    have hl := (mul_eq_zero.mp h0).resolve_left hM.ne'
    intro i hi
    cases i with
    | zero => exact hd
    | succ i =>
      exact ih (fun j => d (j+1)) hl (fun j hj => h (j+1) (by omega)) i (by omega)

theorem expensive (M : ℤ) (hM : 0 < M) (d : ℕ → ℤ) (n : ℕ)
    (h0 : code M d n = 0) (h : ∃ i, i<n ∧ d i ≠ 0) :
    ∃ i, i < n ∧ M ≤ |d i| := by
  by_contra! hn
  obtain ⟨i,hi,hd⟩ := h
  exact hd (safeCode M hM d n h0 hn i hi)

end
end QuietSlope
