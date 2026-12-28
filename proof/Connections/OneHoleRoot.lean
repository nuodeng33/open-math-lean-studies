module

public import MatrixCertificates.DegreeSixAlgebraic

/-! Polynomial part of the square root at infinity, with degree 20 as a special case.
The input is monic. No centering hypothesis is needed. -/

public section

namespace MultiplicationBudget.OneHole
open Polynomial
noncomputable section

private theorem drop {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n+1)
    (hc : p.coeff (n+1) = 0) : p.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases e : i = n+1
  · exact e.symm ▸ hc
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem cancel {J y : ℝ[X]} {n d : ℕ}
    (hd : J.natDegree ≤ d) (hc : J.coeff d = 1)
    (lo : d ≤ n+1) (hi : n+1 < 2*d) (hs : (J^2 - y).natDegree ≤ n+1) :
    ∃ K : ℝ[X], K.natDegree ≤ d ∧ K.coeff d = 1 ∧ (K^2-y).natDegree ≤ n := by
  let j := n+1-d
  have hj : d + j = n+1 := by unfold j; omega
  let c := -(J^2 - y).coeff (n+1) / 2
  let b : ℝ[X] := C c * X^j
  have bd : b.natDegree ≤ j := by
    unfold b
    exact (natDegree_mul_le ..).trans (by simp)
  have low : b.natDegree < d := by omega
  refine ⟨J+b, (natDegree_add_le ..).trans (max_le hd low.le), ?_, ?_⟩
  · rw [coeff_add, coeff_eq_zero_of_natDegree_lt low, add_zero, hc]
  have e : (J+b)^2-y = (J^2-y) + (C (2*c) * J) * X^j + b^2 := by
    rw [map_mul, map_ofNat]
    unfold b
    ring
  have small : (b^2).natDegree < n+1 :=
    (natDegree_pow_le ..).trans_lt (by omega)
  rw [e]
  apply drop
  · apply (natDegree_add_le ..).trans
    apply max_le _ small.le
    apply (natDegree_add_le ..).trans
    apply max_le hs
    have hd' : (C (2*c) * J).natDegree ≤ d :=
      (natDegree_mul_le ..).trans (by rw [natDegree_C, zero_add]; exact hd)
    exact (natDegree_mul_le ..).trans (by rw [natDegree_X_pow]; omega)
  · rw [coeff_add, coeff_eq_zero_of_natDegree_lt small, add_zero, coeff_add,
        ← hj, coeff_mul_X_pow, coeff_C_mul, hc, hj]
    unfold c
    ring

theorem polynomial_root_at {d : ℕ} (pos : 0 < d) (y : ℝ[X]) (hd : y.natDegree ≤ 2*d)
    (hc : y.coeff (2*d) = 1) :
    ∃ J : ℝ[X], J.natDegree ≤ d ∧ J.coeff d = 1 ∧ (J^2-y).natDegree < d := by
  have descend (k : ℕ) (hk : k ≤ d) :
      ∃ J : ℝ[X], J.natDegree ≤ d ∧ J.coeff d = 1 ∧ (J^2-y).natDegree ≤ 2*d-1-k := by
    induction k with
    | zero =>
      refine ⟨X^d, by simp, by simp, ?_⟩
      rw [← pow_mul, Nat.mul_comm d, Nat.sub_zero]
      apply drop
      · exact (natDegree_sub_le ..).trans (by rw [natDegree_X_pow]; omega)
      · rw [show 2*d-1+1 = 2*d by omega, coeff_sub, coeff_X_pow, hc]
        simp
    | succ k ih =>
      obtain ⟨J,hj,hl,hs⟩ := ih (by omega)
      exact cancel (n := 2*d-1-(k+1)) hj hl (by omega) (by omega)
        (by rw [show 2*d-1-(k+1)+1 = 2*d-1-k by omega]; exact hs)
  obtain ⟨J,hj,hl,hs⟩ := descend d le_rfl
  exact ⟨J,hj,hl,by omega⟩

theorem polynomial_root (y : ℝ[X]) (hd : y.natDegree ≤ 20) (hc : y.coeff 20 = 1) :
    ∃ J : ℝ[X], J.natDegree ≤ 10 ∧ J.coeff 10 = 1 ∧ (J^2-y).natDegree ≤ 9 := by
  obtain ⟨J,hj,hl,hr⟩ := polynomial_root_at (by decide : 0 < 10) y hd hc
  exact ⟨J,hj,hl,by omega⟩

end
end MultiplicationBudget.OneHole
