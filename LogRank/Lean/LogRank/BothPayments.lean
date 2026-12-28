module

public import LogRank.UniversalTests

/-! Two relative bounds give absolute payment by a single
function, with a constant added only for nonnegativity. -/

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

variable {S : Potential X Y}

def addValue (T S : Potential X Y) (c : ℝ) : Potential X Y :=
  fun p q => T p q + S p q + c

omit [DecidableEq X] [DecidableEq Y] in
theorem color_bound (f : X → Y → Bool) (b : Bool)
    {p : X → ℝ} {q : Y → ℝ} (hp : Mass p) (hq : Mass q) :
    pair (colorMatrix f b) p q ∈ Set.Icc (0:ℝ) 1 := by
  apply avg_range hp
  intro x
  refine avg_range hq fun y => ?_
  rw [colorMatrix_apply]
  split <;> simp

omit [DecidableEq X] [DecidableEq Y] in
theorem relative_range (ht : Relative (colorMatrix f b) (2^d) T)
    {p : X → ℝ} {q : Y → ℝ} (hp : Mass p) (hq : Mass q) :
    |T p q| ≤ 2*((d:ℝ)+1) := by
  apply (ht.bound _ _ hp hq).trans
  let u := pair (colorMatrix f b) p q
  have hx : u ∈ Set.Icc (0:ℝ) 1 := color_bound f b hp hq
  have hh := Signal.portion hx.1 (show (0:ℝ) < 1 by norm_num)
  rw [Real.log_one] at hh
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hd : (d:ℝ)*log 2 ≤ d := mul_le_of_le_one_right (by positivity) log_two_small
  change 2*u*((d:ℝ)*log 2-log u) ≤ _
  linarith only [hh,hx.1,mul_le_mul_of_nonneg_left hd hx.1,
    mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg (α := ℝ) d)]

omit [DecidableEq X] [DecidableEq Y] in
theorem combine (ht : Relative (colorMatrix f true) (2^d) T)
    (hs : Relative (colorMatrix f false) (2^d) S) :
    Controls (bitMatrix f) (8*((d:ℝ)+1)) (addValue T S (4*((d:ℝ)+1))) := by
  constructor
  · intro p q hp hq
    have h₁ := abs_le.mp (relative_range ht hp hq)
    have h₂ := abs_le.mp (relative_range hs hp hq)
    unfold addValue
    constructor <;> linarith
  intro I _ w P Q hw hp hq
  have h₀ := add_le_add (ht.pay w P Q hw hp hq) (hs.pay w P Q hw hp hq)
  have he i := complement f true (hp i) (hq i)
  have hv := complement f true (mass_mix hw hp) (mass_mix hw hq)
  simp only [Bool.not_true,colorMatrix_true] at he hv
  simp only [reduction,he,hv,colorMatrix_true,avg_minus,avg_const hw,
    sub_sub_sub_cancel_left] at h₀
  simp only [addValue,avg_plus,avg_const hw,rewardAt]
  rcases le_total (avg w (fun i => pair (bitMatrix f) (P i) (Q i)))
    (pair (bitMatrix f) (mix w P) (mix w Q)) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)] at h₀
    linarith only [h₀]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)] at h₀
  linarith only [h₀]

end LogRank.Corners
