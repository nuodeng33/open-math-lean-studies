import FirstRank.Point

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000


variable {R : Type} [CommRing R]

theorem Kernel.rescale {z : Point R} (h : Kernel z) (c : R) :
    Kernel (weighted z c) := by
  constructor
  · calc
      row13 (weighted z c) = row13 z * c^1 := by simp only [row13,weighted]; ring
      _ = 0 := by rw [h.r13,zero_mul]
  · calc
      row12 (weighted z c) = row12 z * c^2 := by simp only [row12,weighted]; ring
      _ = 0 := by rw [h.r12,zero_mul]
  · calc
      row11 (weighted z c) = row11 z * c^3 := by simp only [row11,weighted]; ring
      _ = 0 := by rw [h.r11,zero_mul]
  · calc
      row10 (weighted z c) = row10 z * c^4 := by simp only [row10,weighted]; ring
      _ = 0 := by rw [h.r10,zero_mul]
  · calc
      row9 (weighted z c) = row9 z * c^5 := by simp only [row9,weighted]; ring
      _ = 0 := by rw [h.r9,zero_mul]
  · calc
      row8 (weighted z c) = row8 z * c^6 := by simp only [row8,weighted]; ring
      _ = 0 := by rw [h.r8,zero_mul]
  · calc
      row7 (weighted z c) = row7 z * c^7 := by simp only [row7,weighted]; ring
      _ = 0 := by rw [h.r7,zero_mul]
  · calc
      row6 (weighted z c) = row6 z * c^8 := by simp only [row6,weighted]; ring
      _ = 0 := by rw [h.r6,zero_mul]
  · calc
      row5 (weighted z c) = row5 z * c^9 := by simp only [row5,weighted]; ring
      _ = 0 := by rw [h.r5,zero_mul]
  · calc
      row4 (weighted z c) = row4 z * c^10 := by simp only [row4,weighted]; ring
      _ = 0 := by rw [h.r4,zero_mul]
  · calc
      row3 (weighted z c) = row3 z * c^11 := by simp only [row3,weighted]; ring
      _ = 0 := by rw [h.r3,zero_mul]
  · calc
      row2 (weighted z c) = row2 z * c^12 := by simp only [row2,weighted]; ring
      _ = 0 := by rw [h.r2,zero_mul]
  · calc
      row1 (weighted z c) = row1 z * c^13 := by simp only [row1,weighted]; ring
      _ = 0 := by rw [h.r1,zero_mul]
  · calc
      row0 (weighted z c) = row0 z * c^14 := by simp only [row0,weighted]; ring
      _ = 0 := by rw [h.r0,zero_mul]

#print axioms Kernel.rescale

end
end MultiplicationBudget.BReflection.FirstRank
