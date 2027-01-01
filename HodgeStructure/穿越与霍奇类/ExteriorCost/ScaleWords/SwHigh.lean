import SwBase

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a x y z : Module.End K V} {i j m n : ℕ}

theorem pure_mul (u : Pure a i x) (v : Pure a j y) : Pure a (i+j) (x*y) := by
  unfold Pure at *
  rw [ad_mul,u,v,smul_mul_assoc,mul_smul_comm,Nat.cast_add,add_smul]

theorem high_left (u : Pure a i x) (v : High a n y) : High a (i+n) (x*y) := by
  induction v with
  | zero => rw [mul_zero]; exact High.zero
  | term h p => exact High.term (Nat.add_le_add_left h i) (pure_mul u p)
  | add _ _ hl hr => rw [mul_add]; exact hl.add hr
  | scale c _ hv => rw [mul_smul_comm]; exact hv.scale c

theorem lower (u : High a m x) (h : n ≤ m) : High a n x := by
  induction u with
  | zero => exact High.zero
  | term g p => exact High.term (le_trans h g) p
  | add _ _ p q => exact p.add q
  | scale c _ p => exact p.scale c

theorem high_mul (u : High a m x) (v : High a n y) : High a (m+n) (x*y) := by
  induction u with
  | zero => rw [zero_mul]; exact High.zero
  | term h p => exact lower (high_left p v) (Nat.add_le_add_right h n)
  | add _ _ hl hr => rw [add_mul]; exact hl.add hr
  | scale c _ hv => rw [smul_mul_assoc]; exact hv.scale c

end ScaleWords
