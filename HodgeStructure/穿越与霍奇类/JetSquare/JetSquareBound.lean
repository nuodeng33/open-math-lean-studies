import JetSquareRaise

namespace JetSquare

open Polynomial

theorem step_deg (l : ℕ) {p : ℚ[X]} (a : ℚ[X]) (h : p.natDegree ≤ l) :
    (step l p a).natDegree ≤ l+1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le (h.trans (Nat.le_succ l))
  apply natDegree_mul_le.trans
  simp only [natDegree_X_pow,natDegree_C,add_zero,le_refl]

theorem extend {l : ℕ} {p : ℚ[X]} (h : Root l p) : ∃ r, Root (l+1) r := by
  obtain ⟨hd,hp,⟨a,ha⟩⟩ := h
  refine ⟨step l p a,step_deg l a hd,step_zero l a hp,?_⟩
  rw [factor l p a ha,pow_succ X (l+1)]
  exact mul_dvd_mul_left _ (drop l a hp)

end JetSquare
