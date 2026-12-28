module

public import LogRank.LookupRows

/-! An exact factorization in rank dimensions to which the
interior construction applies. Maximal minors are not assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

def raw (r : ℕ) : Potential (Bits r) (Fin r) := inside rowV colV

theorem raw_ready (r : ℕ) : Ready lookup (raw r) (64*scale r) := by
  have hc := inside_controls (r := r) rowV_range colV_range rowV_value
  refine ⟨hc,fun b z hz hh => ?_⟩
  rw [lookup_rank] at hh
  have hv := hh.trans (step_range _).2
  have ht : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.le,by linarith⟩
  exact ⟨hz,by linarith,by_controls (other hc b) ht,
    fun x x' y _ _ => (row_inside rowV_range colV_range ht x x' y).trans (endpoint_bound hh),
    fun x y y' _ _ => (col_inside rowV_range colV_range ht x y y').trans (endpoint_bound hh)⟩

theorem raw_invariant (r : ℕ) : Invariant (bitMatrix lookup) (raw r) := by
  intro p q p' q' hp hq
  have he : center p rowV = center p' rowV := by
    ext j
    exact hp j
  have h (i : Fin r) : bitMatrix lookup (spike i) = point i := by
    ext j
    simp [spike,lookup,point]
  have hu : q = q' := by
    ext i
    have hh := hq (spike i)
    rw [h] at hh
    simpa [avg,point] using hh
  unfold raw inside
  rw [he,hu]

theorem raw_gap (hz : z ∈ Set.Icc (0:ℝ) 1) (x x' : Bits r) (y : Fin r) :
    2*rate r*z*(1-z)*distN x x' ≤ rowGap (raw r) z x x' y := by
  have hh (x : Bits r) : Good (polar rowV) (rowV x) :=
    ⟨rowV_range x,fun _ h => h.2 x⟩
  simp only [rowGap,raw,inside,chord_center,point_center,← row_sep]
  exact big_gap (hh x) (hh x') (half_polar (colV_range y))
    (half_unit (colV_range y).1) hz

theorem rate_large (hm : 3 ≤ m) : (1:ℝ)/4 < rate (8*m+1)*m := by
  have he : 4 ≤ height (8*m+1) :=
    (show 4 ≤ height 8 by decide).trans (height_mono (by omega))
  have hv : (4:ℝ) ≤ height (8*m+1) := by exact_mod_cast he
  have hu : (2:ℝ)^height (8*m+1) ≤ 2*(8*m+1:ℝ) := by
    have hh := Nat.pow_log_le_self 2 (Nat.succ_ne_zero (8*m))
    have hn : 2^height (8*m+1) ≤ 2*(8*m+1) := by
      rw [height,pow_succ']
      exact Nat.mul_le_mul_left 2 hh
    exact_mod_cast hn
  have h : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [rate,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),scale]
  nlinarith only [hu,h,mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hv 2) (Nat.cast_nonneg (α := ℝ) m)]

end LogRank.Corners
