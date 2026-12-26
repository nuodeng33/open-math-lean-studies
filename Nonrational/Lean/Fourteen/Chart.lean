module

public import Fourteen.Ridges

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! Normalize four supporting forms by positive scalars. The first three
are projected coordinates. The fourth measures the height over ZBFUW.
No coordinates of a candidate realization are prescribed. -/

def ratio (p : Fin 14 → Vec) (L : Fin 20 → Form) : ℝ :=
  (L 17 (p 1) / L 15 (p 1)) * L 15 (p 0) / L 17 (p 0)

structure Chart (p : Fin 14 → Vec) (x : ℝ) where
  a : Form
  b : Form
  c : Form
  v : Form
  pos : 0 < x
  xeq : b (p 0) = x * a (p 0)
  ce : 0 < a (p 5)
  y : b (p 1) = a (p 1)
  z : c (p 4) = a (p 4)
  e : v (p 7) = b (p 7)
  a7 : a (p 7) = 0
  a11 : a (p 11) = 0
  a2 : a (p 2) = 0
  a9 : a (p 9) = 0
  a12 : a (p 12) = 0
  a13 : a (p 13) = 0
  b4 : b (p 4) = 0
  b11 : b (p 11) = 0
  b6 : b (p 6) = 0
  b10 : b (p 10) = 0
  b9 : b (p 9) = 0
  b12 : b (p 12) = 0
  b2 : b (p 2) = 0
  c7 : c (p 7) = 0
  c11 : c (p 11) = 0
  c6 : c (p 6) = 0
  c10 : c (p 10) = 0
  c1 : c (p 1) = 0
  v4 : v (p 4) = 0
  v11 : v (p 11) = 0
  v2 : v (p 2) = 0
  v8 : v (p 8) = 0
  v13 : v (p 13) = 0

theorem Anchors.chart {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Anchors p L) :
    Nonempty (Chart p (ratio p L)) := by
  let sy := L 17 (p 1) / L 15 (p 1)
  let sb := L 17 (p 4) / L 12 (p 4)
  let se := (sy * L 15 (p 7)) / L 16 (p 7)
  have dy := h.pos 15 1 (by decide) (by decide)
  have db := h.pos 12 4 (by decide) (by decide)
  have de := h.pos 16 7 (by decide) (by decide)
  have dx := h.pos 17 0 (by decide) (by decide)
  have py : 0 < sy := div_pos (h.pos 17 1 (by decide) (by decide)) dy
  refine ⟨⟨L 17, sy • L 15, sb • L 12, se • L 16,
    div_pos (mul_pos py (h.pos 15 0 (by decide) (by decide))) dx, ?_, h.pos 17 5 (by decide) (by decide),
    ?_, ?_, ?_,
    h.zero 17 7 (by decide) (by decide),
    h.zero 17 11 (by decide) (by decide),
    h.zero 17 2 (by decide) (by decide),
    h.zero 17 9 (by decide) (by decide),
    h.zero 17 12 (by decide) (by decide),
    h.zero 17 13 (by decide) (by decide),
    by simp [h.zero 15 4 (by decide) (by decide)],
    by simp [h.zero 15 11 (by decide) (by decide)],
    by simp [h.zero 15 6 (by decide) (by decide)],
    by simp [h.zero 15 10 (by decide) (by decide)],
    by simp [h.zero 15 9 (by decide) (by decide)],
    by simp [h.zero 15 12 (by decide) (by decide)],
    by simp [h.zero 15 2 (by decide) (by decide)],
    by simp [h.zero 12 7 (by decide) (by decide)],
    by simp [h.zero 12 11 (by decide) (by decide)],
    by simp [h.zero 12 6 (by decide) (by decide)],
    by simp [h.zero 12 10 (by decide) (by decide)],
    by simp [h.zero 12 1 (by decide) (by decide)],
    by simp [h.zero 16 4 (by decide) (by decide)],
    by simp [h.zero 16 11 (by decide) (by decide)],
    by simp [h.zero 16 2 (by decide) (by decide)],
    by simp [h.zero 16 8 (by decide) (by decide)],
    by simp [h.zero 16 13 (by decide) (by decide)]⟩⟩
  · exact (div_mul_cancel₀ _ dx.ne').symm
  · exact div_mul_cancel₀ _ dy.ne'
  · exact div_mul_cancel₀ _ db.ne'
  · exact div_mul_cancel₀ _ de.ne'

end Fourteen
