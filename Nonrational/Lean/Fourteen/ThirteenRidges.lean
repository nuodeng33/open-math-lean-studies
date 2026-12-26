module

public import Fourteen.ThirteenBasic
public import Fourteen.Triangular
public import Fourteen.Anchors

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Thirteen
open Fourteen

/-! The thirteen-point model reuses V in the auxiliary slot d. Only
five rows of the twenty-slot template are read. All other row slots
are filled with the first form and are never queried. -/

def slot : Fin 14 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 11, 12]
def row : Fin 20 → Fin 21 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 2, 0, 0, 1, 3, 0, 0, 0]

private theorem match_anchor : ∀ f i, needed f i = true →
    onFace (row f) (slot i) = Fourteen.onFace f i := by decide

variable {p : Fin 13 → Vec} {L : Fin 21 → Form} (h : Pattern p L)
include h

theorem Pattern.anchors : Anchors (p ∘ slot) (L ∘ row) := by
  intro f i hn
  simpa only [Function.comp_apply, match_anchor f i hn] using h (row f) (slot i)

theorem Pattern.zero (f : Fin 21) (i : Fin 13) (hz : onFace f i = true) : L f (p i) = 0 := by
  simpa only [hz, ite_true] using h f i

theorem Pattern.pos (f : Fin 21) (i : Fin 13) (hz : onFace f i = false) : 0 < L f (p i) := by
  simpa [hz] using h f i

theorem Pattern.viaBEUX (D : Form)
    (hi : D (p 4) = 0) (hj : D (p 7) = 0) (hk : D (p 10) = 0) : D (p 0) = 0 :=
  triangular_face (p 4) (p 10) (p 7) (p 0) (p 1) (p 2)
    (L 0) (L 4) (L 1) D (L 9) (L 10)
    (h.pos 0 4 (by decide))
    (h.zero 4 4 (by decide)) (h.pos 4 10 (by decide))
    (h.zero 1 4 (by decide)) (h.zero 1 10 (by decide)) (h.pos 1 7 (by decide))
    (h.zero 9 4 (by decide)) (h.zero 9 10 (by decide)) (h.zero 9 7 (by decide))
    (h.zero 9 0 (by decide)) (h.pos 9 1 (by decide))
    (h.zero 10 4 (by decide)) (h.zero 10 10 (by decide)) (h.zero 10 7 (by decide))
    (h.zero 10 0 (by decide)) (h.zero 10 1 (by decide)) (h.pos 10 2 (by decide))
    hi hk hj

theorem Pattern.viaXDVA (D : Form)
    (hi : D (p 0) = 0) (hj : D (p 6) = 0) (hk : D (p 11) = 0) : D (p 3) = 0 :=
  triangular_face (p 0) (p 11) (p 6) (p 3) (p 1) (p 2)
    (L 0) (L 7) (L 13) D (L 8) (L 11)
    (h.pos 0 0 (by decide))
    (h.zero 7 0 (by decide)) (h.pos 7 11 (by decide))
    (h.zero 13 0 (by decide)) (h.zero 13 11 (by decide)) (h.pos 13 6 (by decide))
    (h.zero 8 0 (by decide)) (h.zero 8 11 (by decide)) (h.zero 8 6 (by decide))
    (h.zero 8 3 (by decide)) (h.pos 8 1 (by decide))
    (h.zero 11 0 (by decide)) (h.zero 11 11 (by decide)) (h.zero 11 6 (by decide))
    (h.zero 11 3 (by decide)) (h.zero 11 1 (by decide)) (h.pos 11 2 (by decide))
    hi hk hj

theorem Pattern.viaYzVC (D : Form)
    (hi : D (p 1) = 0) (hj : D (p 9) = 0) (hk : D (p 11) = 0) : D (p 5) = 0 :=
  triangular_face (p 1) (p 11) (p 9) (p 5) (p 7) (p 0)
    (L 0) (L 10) (L 2) D (L 13) (L 18)
    (h.pos 0 1 (by decide))
    (h.zero 10 1 (by decide)) (h.pos 10 11 (by decide))
    (h.zero 2 1 (by decide)) (h.zero 2 11 (by decide)) (h.pos 2 9 (by decide))
    (h.zero 13 1 (by decide)) (h.zero 13 11 (by decide)) (h.zero 13 9 (by decide))
    (h.zero 13 5 (by decide)) (h.pos 13 7 (by decide))
    (h.zero 18 1 (by decide)) (h.zero 18 11 (by decide)) (h.zero 18 9 (by decide))
    (h.zero 18 5 (by decide)) (h.zero 18 7 (by decide)) (h.pos 18 0 (by decide))
    hi hk hj

theorem Pattern.viaYBUA (D : Form)
    (hi : D (p 1) = 0) (hj : D (p 4) = 0) (hk : D (p 10) = 0) : D (p 3) = 0 :=
  triangular_face (p 1) (p 10) (p 4) (p 3) (p 6) (p 0)
    (L 0) (L 11) (L 2) D (L 10) (L 17)
    (h.pos 0 1 (by decide))
    (h.zero 11 1 (by decide)) (h.pos 11 10 (by decide))
    (h.zero 2 1 (by decide)) (h.zero 2 10 (by decide)) (h.pos 2 4 (by decide))
    (h.zero 10 1 (by decide)) (h.zero 10 10 (by decide)) (h.zero 10 4 (by decide))
    (h.zero 10 3 (by decide)) (h.pos 10 6 (by decide))
    (h.zero 17 1 (by decide)) (h.zero 17 10 (by decide)) (h.zero 17 4 (by decide))
    (h.zero 17 3 (by decide)) (h.zero 17 6 (by decide)) (h.pos 17 0 (by decide))
    hi hk hj

theorem Pattern.viaZzAF (D : Form)
    (hi : D (p 2) = 0) (hj : D (p 9) = 0) (hk : D (p 3) = 0) : D (p 8) = 0 :=
  triangular_face (p 2) (p 9) (p 3) (p 8) (p 6) (p 0)
    (L 2) (L 3) (L 0) D (L 14) (L 19)
    (h.pos 2 2 (by decide))
    (h.zero 3 2 (by decide)) (h.pos 3 9 (by decide))
    (h.zero 0 2 (by decide)) (h.zero 0 9 (by decide)) (h.pos 0 3 (by decide))
    (h.zero 14 2 (by decide)) (h.zero 14 9 (by decide)) (h.zero 14 3 (by decide))
    (h.zero 14 8 (by decide)) (h.pos 14 6 (by decide))
    (h.zero 19 2 (by decide)) (h.zero 19 9 (by decide)) (h.zero 19 3 (by decide))
    (h.zero 19 8 (by decide)) (h.zero 19 6 (by decide)) (h.pos 19 0 (by decide))
    hi hj hk

theorem Pattern.viaEFUC (D : Form)
    (hi : D (p 7) = 0) (hj : D (p 8) = 0) (hk : D (p 10) = 0) : D (p 5) = 0 :=
  triangular_face (p 7) (p 10) (p 8) (p 5) (p 0) (p 1)
    (L 1) (L 6) (L 0) D (L 5) (L 9)
    (h.pos 1 7 (by decide))
    (h.zero 6 7 (by decide)) (h.pos 6 10 (by decide))
    (h.zero 0 7 (by decide)) (h.zero 0 10 (by decide)) (h.pos 0 8 (by decide))
    (h.zero 5 7 (by decide)) (h.zero 5 10 (by decide)) (h.zero 5 8 (by decide))
    (h.zero 5 5 (by decide)) (h.pos 5 0 (by decide))
    (h.zero 9 7 (by decide)) (h.zero 9 10 (by decide)) (h.zero 9 8 (by decide))
    (h.zero 9 5 (by decide)) (h.zero 9 0 (by decide)) (h.pos 9 1 (by decide))
    hi hk hj

theorem Pattern.viaXZWC (D : Form)
    (hi : D (p 0) = 0) (hj : D (p 2) = 0) (hk : D (p 12) = 0) : D (p 5) = 0 :=
  triangular_face (p 0) (p 2) (p 12) (p 5) (p 9) (p 1)
    (L 0) (L 7) (L 14) D (L 15) (L 16)
    (h.pos 0 0 (by decide))
    (h.zero 7 0 (by decide)) (h.pos 7 2 (by decide))
    (h.zero 14 0 (by decide)) (h.zero 14 2 (by decide)) (h.pos 14 12 (by decide))
    (h.zero 15 0 (by decide)) (h.zero 15 2 (by decide)) (h.zero 15 12 (by decide))
    (h.zero 15 5 (by decide)) (h.pos 15 9 (by decide))
    (h.zero 16 0 (by decide)) (h.zero 16 2 (by decide)) (h.zero 16 12 (by decide))
    (h.zero 16 5 (by decide)) (h.zero 16 9 (by decide)) (h.pos 16 1 (by decide))
    hi hj hk

theorem Pattern.seven : Seven (p ∘ slot) :=
  ⟨h.viaBEUX, h.viaXDVA, h.viaYzVC, h.viaYBUA, h.viaZzAF, h.viaEFUC, h.viaXZWC⟩

end Thirteen
