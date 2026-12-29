import BandCritical

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable [DecidableEq ι]

def unitAt (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

def anchor (w : ι → ℝ) (R : ℝ) (i j : ι) :=
  unitAt i j - w i / (R*(R+1)) * w j

def moving (w : ι → ℝ) (R b : ℝ) (j : ι) := b / R * w j

theorem unit_dot (i : ι) (w : ι → ℝ) : dot (unitAt i) w = w i := by
  simp [unitAt,dot]

theorem along (w : ι → ℝ) (R : ℝ) (i : ι) (x : ι → ℝ) :
    dot (anchor w R i) x = x i - w i / (R*(R+1))* dot w x := by
  rw [← unit_dot i x]
  unfold dot anchor
  simp_rw [sub_mul, sum_sub_distrib, mul_assoc, mul_sum]

theorem along_moving (w : ι → ℝ) {R : ℝ} (hR : 0 < R) (hs : R^2 = 1+square w)
    (i : ι) : dot (anchor w R i) w = w i / R := by
  rw [along]
  change _ - _ * square w = _
  rw [show square w = R^2-1 by linarith]
  have h : 0 < R+1 := by linarith
  field_simp
  ring

theorem anchor_dot (w : ι → ℝ) {R : ℝ} (hR : 0 < R) (hs : R^2 = 1+square w)
    (i j : ι) :
    dot (anchor w R i) (anchor w R j) = unitAt j i - w i * w j / R^2 := by
  rw [along, commute w, along_moving w hR hs]
  unfold anchor
  have h : 0 < R+1 := by linarith
  field_simp
  ring

theorem move_dot (w : ι → ℝ) {R : ℝ} (hR : 0 < R) (hs : R^2 = 1+square w)
    (b : ℝ) (i : ι) : dot (anchor w R i) (moving w R b) = b * w i / R^2 := by
  have h : dot (anchor w R i) (moving w R b) = b / R * dot (anchor w R i) w := by
    unfold dot moving
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [h,along_moving w hR hs]
  ring

omit [DecidableEq ι] in
theorem moving_sq (w : ι → ℝ) {R : ℝ} (hR : 0 < R) (hs : R^2 = 1+square w)
    (b : ℝ) : square (moving w R b) = b^2 - b^2/R^2 := by
  have h : square (moving w R b) = (b/R)^2 * square w := by
    unfold square dot moving
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [h,show square w = R^2-1 by linarith]
  field_simp

end Band
