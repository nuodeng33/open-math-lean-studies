module

public import TensorFrontiers.TR19.Isolation.Family
public import TensorFrontiers.TR19.Grid

/-!
# TR-19 by an integer polynomial and a positive rational isolating interval

The data are obtained from the dimensions by two integer projections and a
finite rational grid. The auxiliary polynomial X P makes zero a reference
root for the separation estimate. It guarantees a strictly positive lower
endpoint even if P does not vanish at zero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open TensorFrontiers.TR19.Grid
open scoped Polynomial

namespace TensorFrontiers.TR19.Isolation

structure Certificate where
  poly : ℤ[X]
  lower : ℚ
  upper : ℚ

/-- Interpret a certificate as a closed interval together with an equation. -/
def Certificate.Contains (c : Certificate) (s : ℝ) : Prop :=
  s ∈ Set.Icc (c.lower : ℝ) (c.upper : ℝ) ∧
    c.poly.eval₂ (Int.castRingHom ℝ) s = 0

variable {d : ℕ} (n : Fin d → ℕ)

/-- Separation between distinct roots of P, and also between any nonzero
root of P and zero. -/
def gap : ℚ := separation (Polynomial.X * polynomial n)

def boxSize : ℕ := resolution n (gap n)

/-- The output uses no real arithmetic or root selection. -/
def certificate : Certificate :=
  let center := gK n (boxSize n)
  ⟨polynomial n, center - gap n / 2, center + gap n / 2⟩

theorem gap_pos : 0 < gap n := separation_pos _

theorem width : (certificate n).upper - (certificate n).lower = gap n := by
  simp only [certificate]
  ring

private theorem augmented_ne : Polynomial.X * polynomial n ≠ 0 :=
  mul_ne_zero Polynomial.X_ne_zero (polynomial_ne n)

variable (hn : ∀ i, 0 < n i)
include hn

private theorem augmented_root :
    (Polynomial.X * polynomial n).eval₂ (Int.castRingHom ℝ) (tau n ^ 2) = 0 := by
  rw [Polynomial.eval₂_mul, polynomial_root n hn, mul_zero]

theorem gap_lt_square : (gap n : ℝ) < tau n ^ 2 := by
  have h : 0 < tau n ^ 2 := sq_pos_of_pos (tau_pos n hn)
  have hz : (Polynomial.X * polynomial n).eval₂ (Int.castRingHom ℝ) 0 = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, zero_mul]
  have hsep := separation_lt (augmented_ne n) (augmented_root n hn) hz h.ne'
  rwa [sub_zero, abs_of_pos h] at hsep

theorem interior :
    ((certificate n).lower : ℝ) < (tau n ^ 2 : ℝ) ∧
    (tau n ^ 2 : ℝ) < ((certificate n).upper : ℝ) := by
  have he := grid_error n hn (boxSize n) (resolution_pos n _)
  have hm : 2 * ((gridConstant n : ℝ) / boxSize n) < (gap n : ℝ) :=
    margin n (gap n) (gap_pos n)
  obtain ⟨hl, hu⟩ := abs_le.mp he
  simp only [certificate]
  push_cast
  constructor <;> linarith

theorem lower_pos : 0 < (certificate n).lower := by
  have hw := congrArg (fun q : ℚ => (q : ℝ)) (width n)
  push_cast at hw
  apply (Rat.cast_pos (K := ℝ)).mp
  linarith [(interior n hn).2, gap_lt_square n hn]

/-- Exactly one real root occurs even in the closed interval. -/
theorem contains_iff (s : ℝ) : (certificate n).Contains s ↔ s = tau n ^ 2 := by
  constructor
  · rintro ⟨⟨hl, hu⟩, he⟩
    by_contra hne
    have hs : (Polynomial.X * polynomial n).eval₂ (Int.castRingHom ℝ) s = 0 := by
      rw [Polynomial.eval₂_mul, show (polynomial n).eval₂ (Int.castRingHom ℝ) s = 0 from he, mul_zero]
    have hgap : (gap n : ℝ) < |s - tau n ^ 2| :=
      separation_lt (augmented_ne n) hs (augmented_root n hn) hne
    have hw := congrArg (fun q : ℚ => (q : ℝ)) (width n)
    push_cast at hw
    obtain ⟨ht, ht'⟩ := interior n hn
    apply hgap.not_ge
    rw [abs_le]
    constructor <;> linarith
  · rintro rfl
    obtain ⟨hl, hu⟩ := interior n hn
    exact ⟨⟨hl.le, hu.le⟩, polynomial_root n hn⟩

theorem unique_root : ∃! s : ℝ, (certificate n).Contains s :=
  ⟨tau n ^ 2, (contains_iff n hn _).mpr rfl, fun s => (contains_iff n hn s).mp⟩

/-- The nonnegative square root of the isolated number is both the attained
minimum ratio and the largest constant in the norm inequality. -/
theorem sharp {s : ℝ} (hs : (certificate n).Contains s) :
    IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
      (Real.sqrt s) ∧
    IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
      (Real.sqrt s) := by
  rw [(contains_iff n hn _).mp hs, Real.sqrt_sq (tau_pos n hn).le]
  exact ⟨tau_isLeast n hn, tau_isGreatest n hn⟩

omit hn in
/-- TR-19 in the stated range of orders and ordered dimensions.
All data on the left of the root test are fixed by n. -/
theorem tr19 (_hd : 3 ≤ d) (_ordered : Monotone n) (hsize : ∀ i, 2 ≤ n i) :
    (certificate n).poly ≠ 0 ∧ 0 < (certificate n).lower ∧
    ((certificate n).lower : ℝ) < tau n ^ 2 ∧ tau n ^ 2 < ((certificate n).upper : ℝ) ∧
    (∀ s : ℝ, (certificate n).Contains s ↔ s = tau n ^ 2) ∧
    (∃! s : ℝ, (certificate n).Contains s) ∧
    ∀ s : ℝ, (certificate n).Contains s →
      IsLeast ((fun T => spectral n T / Real.sqrt (frobSq n T)) '' {T : Tensor n | T ≠ 0})
        (Real.sqrt s) ∧
      IsGreatest {c : ℝ | ∀ T : Tensor n, c * Real.sqrt (frobSq n T) ≤ spectral n T}
        (Real.sqrt s) := by
  have hpos : ∀ i, 0 < n i := fun i => lt_of_lt_of_le (by decide : 0 < 2) (hsize i)
  exact ⟨polynomial_ne n, lower_pos n hpos, (interior n hpos).1, (interior n hpos).2,
    contains_iff n hpos, unique_root n hpos, fun _ => sharp n hpos⟩

end TensorFrontiers.TR19.Isolation
