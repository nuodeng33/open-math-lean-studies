import FirstRank.Point

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000


variable {R : Type} [CommRing R]

theorem Kernel.scale {z : Point R} (h : Kernel z) (c : R) :
    Kernel (projective z c) := by
  constructor
  · calc
      row13 (projective z c) = row13 z * c := by simp only [row13,projective]; ring
      _ = 0 := by rw [h.r13,zero_mul]
  · calc
      row12 (projective z c) = row12 z * c := by simp only [row12,projective]; ring
      _ = 0 := by rw [h.r12,zero_mul]
  · calc
      row11 (projective z c) = row11 z * c := by simp only [row11,projective]; ring
      _ = 0 := by rw [h.r11,zero_mul]
  · calc
      row10 (projective z c) = row10 z * c := by simp only [row10,projective]; ring
      _ = 0 := by rw [h.r10,zero_mul]
  · calc
      row9 (projective z c) = row9 z * c := by simp only [row9,projective]; ring
      _ = 0 := by rw [h.r9,zero_mul]
  · calc
      row8 (projective z c) = row8 z * c := by simp only [row8,projective]; ring
      _ = 0 := by rw [h.r8,zero_mul]
  · calc
      row7 (projective z c) = row7 z * c := by simp only [row7,projective]; ring
      _ = 0 := by rw [h.r7,zero_mul]
  · calc
      row6 (projective z c) = row6 z * c := by simp only [row6,projective]; ring
      _ = 0 := by rw [h.r6,zero_mul]
  · calc
      row5 (projective z c) = row5 z * c := by simp only [row5,projective]; ring
      _ = 0 := by rw [h.r5,zero_mul]
  · calc
      row4 (projective z c) = row4 z * c := by simp only [row4,projective]; ring
      _ = 0 := by rw [h.r4,zero_mul]
  · calc
      row3 (projective z c) = row3 z * c := by simp only [row3,projective]; ring
      _ = 0 := by rw [h.r3,zero_mul]
  · calc
      row2 (projective z c) = row2 z * c := by simp only [row2,projective]; ring
      _ = 0 := by rw [h.r2,zero_mul]
  · calc
      row1 (projective z c) = row1 z * c := by simp only [row1,projective]; ring
      _ = 0 := by rw [h.r1,zero_mul]
  · calc
      row0 (projective z c) = row0 z * c := by simp only [row0,projective]; ring
      _ = 0 := by rw [h.r0,zero_mul]

#print axioms Kernel.scale

end
end MultiplicationBudget.BReflection.FirstRank
