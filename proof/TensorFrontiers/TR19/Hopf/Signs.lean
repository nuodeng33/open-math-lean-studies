module

public import TensorFrontiers.TR19.Hopf.Surface

/-! Antipodal sign bits for vectors and a tie rule for scalar constraints that vanish at a vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

variable {n : ℕ}

def signBit (x : ℝ) : Bit := if 0 < x then 1 else 0

theorem signBit_neg {x : ℝ} (hx : x ≠ 0) : signBit x + signBit (-x) = 1 := by
  rcases lt_or_gt_of_ne hx with h|h
  · simp [signBit,h,not_lt_of_ge h.le]
  simp [signBit,h,not_lt_of_ge h.le]

theorem signBit_eq {x y : ℝ} (h : |x-y| < |x|) : signBit x = signBit y := by
  have hh := abs_lt.mp h
  unfold signBit
  cases le_total 0 x with
  | inl hx =>
    rw [abs_of_nonneg hx] at hh
    rw [ite_eq_left (by linarith : 0 < x),ite_eq_left (by linarith : 0 < y)]
  | inr hx =>
    rw [abs_of_nonpos hx] at hh
    rw [ite_eq_right (by linarith : ¬ 0 < x),ite_eq_right (by linarith : ¬ 0 < y)]

section

variable [NeZero n]

def pickIndex (x : Point n) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ x Finset.univ_nonempty)

theorem largest_ge (x : Point n) (i : Fin n) : x i ≤ x (pickIndex x) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ x Finset.univ_nonempty)).2 i (Finset.mem_univ i)

def largest (x : Point n) : Fin n := pickIndex (fun i => |x i|)

theorem largest_neg (x : Point n) : largest (-x) = largest x := by
  simp [largest]

theorem largest_norm (x : Point n) : |x (largest x)| = ‖x‖ := by
  apply le_antisymm
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm x (largest x)
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact largest_ge (fun i => |x i|) i

def orient (b : Bool) (x : Point n) : Bit :=
  if b then signBit (x (largest x)) else 0

theorem orient_neg (b : Bool) (x : Point n) (hx : x ≠ 0) :
    orient b x + orient b (-x) = bit b := by
  have hp : 0 < |x (largest x)| := (largest_norm x).symm ▸ norm_pos_iff.mpr hx
  cases b
  · simp [orient,bit]
  simpa [bit,orient,largest_neg] using signBit_neg (abs_pos.mp hp)

end

def scalar (v : ℝ) (u : Bit) : Bit := if v = 0 then u else signBit v

theorem scalar_near {v a : ℝ} {u : Bit} (h : |v-a| < |v|) :
    scalar a u = signBit v := by
  have hn : a ≠ 0 := by rintro rfl; simp at h
  simp only [scalar,ite_eq_right hn]
  exact (signBit_eq h).symm

theorem scalar_flip (b : Bool) (v v' : ℝ) (u u' : Bit)
    (hv : v' = if b then -v else v) (hu : u+u' = bit b) :
    scalar v u + scalar v' u' = bit b := by
  rw [hv]
  by_cases h : v = 0
  · simpa [scalar,h] using hu
  cases b
  · simp [scalar,h,bit]
  simpa [bit,scalar,h] using signBit_neg h

end TensorFrontiers.TR19.Hopf
