import FermatLaneOdd

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

variable {v : ℕ → A} (h : Laws v)
include h

theorem rel_5_2 :
    -v 2 + v 10 + v 20 - v 24 + v 42 - v 46 = 0 := by
  calc
    _ = v 10 - (v 2 + (v 24 + (v 46 + (v 68 + (v 90 + (0)))))) := by
      rw [mirror h (j:=42) (k:=68) rfl (by decide) (by decide),
        mirror h (j:=20) (k:=90) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 5 2 (by decide) (by decide) (by decide)

theorem rel_5_4 :
    -v 4 + v 18 + v 20 - v 26 + v 40 - v 48 = 0 := by
  calc
    _ = v 20 - (v 4 + (v 26 + (v 48 + (v 70 + (v 92 + (0)))))) := by
      rw [mirror h (j:=40) (k:=70) rfl (by decide) (by decide),
        mirror h (j:=18) (k:=92) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 5 4 (by decide) (by decide) (by decide)

theorem rel_5_6 :
    -v 6 + v 16 - v 28 + v 30 + v 38 - v 50 = 0 := by
  calc
    _ = v 30 - (v 6 + (v 28 + (v 50 + (v 72 + (v 94 + (0)))))) := by
      rw [mirror h (j:=38) (k:=72) rfl (by decide) (by decide),
        mirror h (j:=16) (k:=94) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 5 6 (by decide) (by decide) (by decide)

theorem rel_5_8 :
    -v 8 + v 14 - v 30 + v 36 + v 40 - v 52 = 0 := by
  calc
    _ = v 40 - (v 8 + (v 30 + (v 52 + (v 74 + (v 96 + (0)))))) := by
      rw [mirror h (j:=36) (k:=74) rfl (by decide) (by decide),
        mirror h (j:=14) (k:=96) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 5 8 (by decide) (by decide) (by decide)

theorem rel_5_10 :
    -v 10 + v 12 - v 32 + v 34 + v 50 - v 54 = 0 := by
  calc
    _ = v 50 - (v 10 + (v 32 + (v 54 + (v 76 + (v 98 + (0)))))) := by
      rw [mirror h (j:=34) (k:=76) rfl (by decide) (by decide),
        mirror h (j:=12) (k:=98) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 5 10 (by decide) (by decide) (by decide)

theorem rel_11_2 :
    -v 2 + v 8 - v 12 + v 18 + v 28 - v 32 + v 38 - v 42 + v 48 - v 52 = 0 := by
  calc
    _ = v 22 - (v 2 + (v 12 + (v 22 + (v 32 + (v 42 + (v 52 + (v 62 + (v 72 + (v 82 + (v 92 + (v 102 + (0)))))))))))) := by
      rw [mirror h (j:=48) (k:=62) rfl (by decide) (by decide),
        mirror h (j:=38) (k:=72) rfl (by decide) (by decide),
        mirror h (j:=28) (k:=82) rfl (by decide) (by decide),
        mirror h (j:=18) (k:=92) rfl (by decide) (by decide),
        mirror h (j:=8) (k:=102) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 11 2 (by decide) (by decide) (by decide)

theorem rel_11_4 :
    -v 4 + v 6 - v 14 + v 16 - v 24 + v 26 - v 34 + v 36 + v 46 - v 54 = 0 := by
  calc
    _ = v 44 - (v 4 + (v 14 + (v 24 + (v 34 + (v 44 + (v 54 + (v 64 + (v 74 + (v 84 + (v 94 + (v 104 + (0)))))))))))) := by
      rw [mirror h (j:=46) (k:=64) rfl (by decide) (by decide),
        mirror h (j:=36) (k:=74) rfl (by decide) (by decide),
        mirror h (j:=26) (k:=84) rfl (by decide) (by decide),
        mirror h (j:=16) (k:=94) rfl (by decide) (by decide),
        mirror h (j:=6) (k:=104) rfl (by decide) (by decide)]
      abel
    _ = 0 := h.fibre 11 4 (by decide) (by decide) (by decide)

end FermatLane
