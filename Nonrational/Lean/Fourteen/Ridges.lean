module

public import Fourteen.Triangular
public import Fourteen.Anchors

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen

/-! Seven incidence implications. Each name records the three premises
and the conclusion, in the point order of Basic. -/

variable {p : Fin 14 → Vec} {L : Fin 20 → Form} (h : Pattern p L)
include h

theorem Pattern.viaBEUX (D : Form)
    (hi : D (p 4) = 0) (hj : D (p 7) = 0) (hk : D (p 11) = 0) : D (p 0) = 0 :=
  triangular_face (p 4) (p 11) (p 7) (p 0) (p 5) (p 1)
    (L 1) (L 6) (L 9) D (L 0) (L 8)
    (h.pos 1 4 (by decide))
    (h.zero 6 4 (by decide)) (h.pos 6 11 (by decide))
    (h.zero 9 4 (by decide)) (h.zero 9 11 (by decide)) (h.pos 9 7 (by decide))
    (h.zero 0 4 (by decide)) (h.zero 0 11 (by decide)) (h.zero 0 7 (by decide))
    (h.zero 0 0 (by decide)) (h.pos 0 5 (by decide))
    (h.zero 8 4 (by decide)) (h.zero 8 11 (by decide)) (h.zero 8 7 (by decide))
    (h.zero 8 0 (by decide)) (h.zero 8 5 (by decide)) (h.pos 8 1 (by decide))
    hi hk hj

theorem Pattern.viaXDdA (D : Form)
    (hi : D (p 0) = 0) (hj : D (p 6) = 0) (hk : D (p 10) = 0) : D (p 3) = 0 :=
  triangular_face (p 6) (p 10) (p 0) (p 3) (p 9) (p 1)
    (L 0) (L 9) (L 12) D (L 1) (L 7)
    (h.pos 0 6 (by decide))
    (h.zero 9 6 (by decide)) (h.pos 9 10 (by decide))
    (h.zero 12 6 (by decide)) (h.zero 12 10 (by decide)) (h.pos 12 0 (by decide))
    (h.zero 1 6 (by decide)) (h.zero 1 10 (by decide)) (h.zero 1 0 (by decide))
    (h.zero 1 3 (by decide)) (h.pos 1 9 (by decide))
    (h.zero 7 6 (by decide)) (h.zero 7 10 (by decide)) (h.zero 7 0 (by decide))
    (h.zero 7 3 (by decide)) (h.zero 7 9 (by decide)) (h.pos 7 1 (by decide))
    hj hk hi

theorem Pattern.viaYzVC (D : Form)
    (hi : D (p 1) = 0) (hj : D (p 9) = 0) (hk : D (p 12) = 0) : D (p 5) = 0 :=
  triangular_face (p 1) (p 12) (p 9) (p 5) (p 10) (p 0)
    (L 3) (L 0) (L 12) D (L 10) (L 11)
    (h.pos 3 1 (by decide))
    (h.zero 0 1 (by decide)) (h.pos 0 12 (by decide))
    (h.zero 12 1 (by decide)) (h.zero 12 12 (by decide)) (h.pos 12 9 (by decide))
    (h.zero 10 1 (by decide)) (h.zero 10 12 (by decide)) (h.zero 10 9 (by decide))
    (h.zero 10 5 (by decide)) (h.pos 10 10 (by decide))
    (h.zero 11 1 (by decide)) (h.zero 11 12 (by decide)) (h.zero 11 9 (by decide))
    (h.zero 11 5 (by decide)) (h.zero 11 10 (by decide)) (h.pos 11 0 (by decide))
    hi hk hj

theorem Pattern.viaYBUA (D : Form)
    (hi : D (p 1) = 0) (hj : D (p 4) = 0) (hk : D (p 11) = 0) : D (p 3) = 0 :=
  triangular_face (p 1) (p 11) (p 4) (p 3) (p 6) (p 0)
    (L 3) (L 1) (L 12) D (L 0) (L 9)
    (h.pos 3 1 (by decide))
    (h.zero 1 1 (by decide)) (h.pos 1 11 (by decide))
    (h.zero 12 1 (by decide)) (h.zero 12 11 (by decide)) (h.pos 12 4 (by decide))
    (h.zero 0 1 (by decide)) (h.zero 0 11 (by decide)) (h.zero 0 4 (by decide))
    (h.zero 0 3 (by decide)) (h.pos 0 6 (by decide))
    (h.zero 9 1 (by decide)) (h.zero 9 11 (by decide)) (h.zero 9 4 (by decide))
    (h.zero 9 3 (by decide)) (h.zero 9 6 (by decide)) (h.pos 9 0 (by decide))
    hi hk hj

theorem Pattern.viaZzAF (D : Form)
    (hi : D (p 2) = 0) (hj : D (p 9) = 0) (hk : D (p 3) = 0) : D (p 8) = 0 :=
  triangular_face (p 2) (p 9) (p 3) (p 8) (p 6) (p 0)
    (L 0) (L 4) (L 5) D (L 3) (L 13)
    (h.pos 0 2 (by decide))
    (h.zero 4 2 (by decide)) (h.pos 4 9 (by decide))
    (h.zero 5 2 (by decide)) (h.zero 5 9 (by decide)) (h.pos 5 3 (by decide))
    (h.zero 3 2 (by decide)) (h.zero 3 9 (by decide)) (h.zero 3 3 (by decide))
    (h.zero 3 8 (by decide)) (h.pos 3 6 (by decide))
    (h.zero 13 2 (by decide)) (h.zero 13 9 (by decide)) (h.zero 13 3 (by decide))
    (h.zero 13 8 (by decide)) (h.zero 13 6 (by decide)) (h.pos 13 0 (by decide))
    hi hj hk

theorem Pattern.viaEFUC (D : Form)
    (hi : D (p 7) = 0) (hj : D (p 8) = 0) (hk : D (p 11) = 0) : D (p 5) = 0 :=
  triangular_face (p 7) (p 11) (p 8) (p 5) (p 13) (p 0)
    (L 1) (L 2) (L 0) D (L 8) (L 19)
    (h.pos 1 7 (by decide))
    (h.zero 2 7 (by decide)) (h.pos 2 11 (by decide))
    (h.zero 0 7 (by decide)) (h.zero 0 11 (by decide)) (h.pos 0 8 (by decide))
    (h.zero 8 7 (by decide)) (h.zero 8 11 (by decide)) (h.zero 8 8 (by decide))
    (h.zero 8 5 (by decide)) (h.pos 8 13 (by decide))
    (h.zero 19 7 (by decide)) (h.zero 19 11 (by decide)) (h.zero 19 8 (by decide))
    (h.zero 19 5 (by decide)) (h.zero 19 13 (by decide)) (h.pos 19 0 (by decide))
    hi hk hj

theorem Pattern.viaXZWC (D : Form)
    (hi : D (p 0) = 0) (hj : D (p 2) = 0) (hk : D (p 13) = 0) : D (p 5) = 0 :=
  triangular_face (p 0) (p 2) (p 13) (p 5) (p 9) (p 1)
    (L 9) (L 0) (L 3) D (L 4) (L 5)
    (h.pos 9 0 (by decide))
    (h.zero 0 0 (by decide)) (h.pos 0 2 (by decide))
    (h.zero 3 0 (by decide)) (h.zero 3 2 (by decide)) (h.pos 3 13 (by decide))
    (h.zero 4 0 (by decide)) (h.zero 4 2 (by decide)) (h.zero 4 13 (by decide))
    (h.zero 4 5 (by decide)) (h.pos 4 9 (by decide))
    (h.zero 5 0 (by decide)) (h.zero 5 2 (by decide)) (h.zero 5 13 (by decide))
    (h.zero 5 5 (by decide)) (h.zero 5 9 (by decide)) (h.pos 5 1 (by decide))
    hi hj hk

theorem Pattern.seven : Seven p :=
  ⟨h.viaBEUX, h.viaXDdA, h.viaYzVC, h.viaYBUA, h.viaZzAF, h.viaEFUC, h.viaXZWC⟩

end Fourteen
