import TestWalls

namespace FourTests
open Wall

/-- Positive denominators cannot support the equation 2 s^2 = 1. -/
theorem impossible (q y : ℤ) (hq : 0 < q) (hy : 0 ≤ y)
    (eqn : 2*y^2 = q^2) : False := by
  have lo : q < 2*y := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hy, mul_le_mul_of_nonneg_left h hq.le]
  have hi : y < q := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hq.le, mul_le_mul_of_nonneg_left h hy]
  exact impossible (2*y-q) (q-y) (by omega) (by omega) (by linear_combination -eqn)
termination_by q.toNat
decreasing_by omega

variable {H E : ℤ} {w p : Row H}

theorem first_axis (h : Pass w p E) (he : 1 ≤ E) : w.a = 0 ∨ p.a = 0 := by
  have h1 := h a 1 0 (by simp only [abs_eq_max_neg]; omega)
  have hw := w.ha
  have hp := p.ha
  simp only [cost, A, B] at h1
  omega

theorem end_axis (h : Pass w p E) (he : 1 ≤ E) (hH : 0 < H) (hw : w.a = 0) :
    H ≤ 3*p.a := by
  have h1 := h c (-1) 0 (by simp only [abs_eq_max_neg]; omega)
  simp only [cost, A, B, hw] at h1
  omega

theorem no_line (ok : Pass w p (4*H)) (hH : 0 < H) (hw : w.a = 0) : False := by
  have hp := end_axis ok (by omega) hH hw
  have hpa : 0 < p.a := by omega
  have h0 := through ok a
  have h1 := through ok b
  have h2 := through ok c
  have h3 := through ok d
  simp only [A, B, hw] at h0 h1 h2 h3
  have hz : w.c = 0 := by
    have he : w.c * p.a = 0 := by linarith only [h0]
    exact (mul_eq_zero.mp he).resolve_right hpa.ne'
  rw [hz] at h1 h2 h3
  have hy : p.b = w.b := by
    apply sub_eq_zero.mp
    have he : H*(p.b - w.b) = 0 := by linarith only [h1,h2]
    exact (mul_eq_zero.mp he).resolve_left hH.ne'
  rw [hy] at h2 h3
  have hc : H*p.c = 3*w.b*p.a := by linarith only [h2]
  have hd : 6*w.b*p.c = H*p.a := by linarith only [h3]
  have he : p.a*(2*(3*w.b)^2-H^2) = 0 := by
    linear_combination -6*w.b*hc + H*hd
  exact impossible H (3*w.b) hH (by have := w.hb; omega)
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpa.ne'))

theorem lower (ok : Pass w p E) (hH : 0 < H) : E < 4*H := by
  by_contra! h'
  have h := ok.mono h'
  rcases first_axis h (by omega) with hw|hp
  · exact no_line h hH hw
  · exact no_line h.flip hH hp

theorem one_row_fails (w : Row H) (hH : 0 < H) : ¬ Pass w w 1 := by
  intro ok
  have hw := or_self_iff.mp (first_axis ok le_rfl)
  have hp := end_axis ok le_rfl hH hw
  omega

end FourTests
