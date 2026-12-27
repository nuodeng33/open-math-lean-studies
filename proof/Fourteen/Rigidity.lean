module

public import Fourteen.Chart
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! Rigidity of a projective slack ratio. Only the indicated incidences and
the positivity at a few labels enter the computation. -/

theorem Chart.quadratic {p : Fin 14 → Vec}
    (h : Seven p) {x : ℝ} (q : Chart p x) : x ^ 2 + x = 1 := by
  have xc : q.a (p 0) = q.c (p 0) :=
    sub_eq_zero.mp (h.viaBEUX (q.a - q.c)
      (by simp [q.z]) (by simp [q.a7, q.c7]) (by simp [q.a11, q.c11]))
  have xv : q.v (p 0) = q.b (p 0) :=
    sub_eq_zero.mp (h.viaBEUX (q.v - q.b)
      (by simp [q.v4, q.b4]) (by simp [q.e]) (by simp [q.v11, q.b11]))
  have ab : q.b (p 3) = x * q.c (p 3) :=
    sub_eq_zero.mp (h.viaXDdA (q.b - x • q.c)
      (by simp [q.xeq, xc]) (by simp [q.b6, q.c6]) (by simp [q.b10, q.c10]))
  have aa : q.a (p 3) - q.b (p 3) = q.c (p 3) :=
    sub_eq_zero.mp (h.viaYBUA (q.a - q.b - q.c)
      (by simp [q.y, q.c1]) (by simp [q.b4, q.z]) (by simp [q.a11, q.b11, q.c11]))
  have cb : q.a (p 5) = q.b (p 5) :=
    sub_eq_zero.mp (h.viaYzVC (q.a - q.b)
      (by simp [q.y]) (by simp [q.a9, q.b9]) (by simp [q.a12, q.b12]))
  have fb : (1 + x) * q.b (p 8) = x * q.a (p 8) :=
    sub_eq_zero.mp (h.viaZzAF ((1 + x) • q.b - x • q.a)
      (by simp [q.a2, q.b2]) (by simp [q.a9, q.b9]) (by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [← aa] at ab
        linarith only [ab]))
  have cv : (1 + x) * (q.b (p 5) - q.v (p 5)) = x * q.a (p 5) :=
    sub_eq_zero.mp (h.viaEFUC ((1 + x) • (q.b - q.v) - x • q.a)
      (by simp [q.a7, q.e]) (by simp [q.v8, fb]) (by simp [q.a11, q.b11, q.v11]))
  have cv' : q.v (p 5) = x * q.a (p 5) :=
    sub_eq_zero.mp (h.viaXZWC (q.v - x • q.a)
      (by simp [xv, q.xeq]) (by simp [q.v2, q.a2]) (by simp [q.v13, q.a13]))
  rw [← cb, cv'] at cv
  apply mul_right_cancel₀ q.ce.ne'
  linarith only [cv]

/-- Every real realization has precisely the positive root of this quadratic
as its distinguished ratio. -/
theorem Anchors.rigidity {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Anchors p L) (hs : Seven p) :
    0 < ratio p L ∧ ratio p L ^ 2 + ratio p L = 1 := by
  obtain ⟨q⟩ := h.chart
  exact ⟨q.pos, q.quadratic hs⟩

theorem rigidity {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L) :
    0 < ratio p L ∧ ratio p L ^ 2 + ratio p L = 1 :=
  h.anchors.rigidity h.seven

end Fourteen
