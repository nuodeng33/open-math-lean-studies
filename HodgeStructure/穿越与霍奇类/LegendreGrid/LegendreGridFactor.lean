import LegendreGridMinors

namespace LegendreGrid

open Matrix

theorem product_diag {p : ℕ} (hp : 2 ≤ p) (q : ℤ) :
    ∏ j : Fin p, (if j.val < 2 then (2 * q : ℤ) else 4) =
      (2 * q) ^ 2 * 4 ^ (p - 2) := by
  let f (i : ℕ) := if i < 2 then 2 * q else 4
  rw [Fin.prod_univ_eq_prod_range f]
  have he := Finset.prod_range_add f 2 (p - 2)
  rw [show 2 + (p-2) = p by omega] at he
  rw [he]
  have ht : ∀ j, f (2 + j) = 4 := by
    intro j
    exact ite_eq_right (by omega : ¬2 + j < 2)
  simp_rw [ht]
  rw [Finset.prod_const, Finset.card_range]
  congr 1
  norm_num [Finset.prod_range_succ, f, sq]

variable {p : ℕ} [Fact p.Prime] {q : ℤ}

theorem upper_dvd (hp : 2 ≤ p) (h : ringChar (ZMod p) ≠ 2) (hq : paid (ZMod p) q) :
    (first (ZMod p)).det ∣ (2 * q) ^ 2 * 4 ^ (p-2) := by
  obtain ⟨y, hy⟩ := twice h hq
  obtain ⟨z, hz⟩ := shifted h hq
  have hu : (short y z).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [top_corner h hy hz i j (le_of_lt hji), ite_eq_right (ne_of_gt hji)]
  refine ⟨(basischange y z).det, ?_⟩
  rw [← Matrix.det_mul, ← Matrix.det_submatrix_equiv_self (pos p)]
  change _ = (short y z).det
  rw [det_of_isUpperTriangular hu, ← product_diag hp q]
  apply Finset.prod_congr rfl
  intro i _
  rw [top_corner h hy hz i i (le_refl _), ite_eq_left rfl]

end LegendreGrid
