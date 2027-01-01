module

public import LogRank.CanopyMany

/-! A bound for tests of nearly full tensor rank by following the large component only. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

variable {x : X → H → ℝ}

def high (K : ℕ) (R : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  (2*(K:ℝ)^4000/R)^m * M + (2^m - 1) * (4/(K:ℝ)^2400)

theorem high_step {M t : ℝ} (hr : 0 < R) (hM : t ≤ M * (K:ℝ)^4000 / R) :
    2*high K R m t + 4/(K:ℝ)^2400 ≤ high K R (m+1) M := by
  unfold high
  rw [pow_succ,pow_succ]
  calc
    _ ≤ 2*((2*(K:ℝ)^4000/R)^m * (M*(K:ℝ)^4000/R) +
        (2^m-1)*(4/(K:ℝ)^2400)) + 4/(K:ℝ)^2400 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM
        (by positivity)) le_rfl) (by norm_num)) le_rfl
    _ = _ := by ring

theorem branch_unit (h : ThinCloud K R U x) (i : ℕ → X)
    (hi : Uses U m i) {v : J → ℝ} (hv : en v ≤ 1) : en (branch x i v m) ≤ 1 := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    change tens (x (i m)) (branch x i v m) ⬝ᵥ tens (x (i m)) (branch x i v m) ≤ 1
    rw [tens_sq]
    exact (mul_le_of_le_one_left (Angle.nn _) (h.unit _ (hi m (by omega)))).trans
      (ih (hi.prev Subset.rfl))

end LogRank.Canopy
