import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

noncomputable section
open PowerSeries
namespace NodeGysin

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Formal geometric series for powers of the hyperplane class. -/
def series (x : S) : S⟦X⟧ := PowerSeries.mk (fun n => x ^ n)

theorem series_coeff (x : S) (n : ℕ) : coeff n (series x) = x ^ n :=
  coeff_mk n _

theorem series_left (x : S) :
    (1 - X * C x) * series x = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_one]
  cases n with
  | zero =>
    simp [series_coeff]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_C_mul, series_coeff, series_coeff, pow_succ']
    simp

/-- Reversing the Chern roots corresponds to changing the sign of X. -/
def dual (f : R⟦X⟧) : R⟦X⟧ := rescale (-1) f

theorem dual_coeff (f : R⟦X⟧) (j : ℕ) :
    coeff j (dual f) = (-1 : R)^j * coeff j f :=
  coeff_rescale _ _ _

theorem dual_map (f : R →+* S) (P : R⟦X⟧) :
    dual (PowerSeries.map f P) = PowerSeries.map f (dual P) := by
  apply PowerSeries.ext
  intro n
  simp only [dual_coeff, coeff_map, map_mul, map_pow, map_neg, map_one]

theorem remove_line (x : S) (F U : S⟦X⟧)
    (line : F = (1 - X * C x) * U) : F * series x = U := by
  rw [line, mul_right_comm, series_left, one_mul]

theorem dual_line (x : S) (F U : S⟦X⟧)
    (line : F = (1 - X * C x) * U) : dual F = (1 + X * C x) * dual U := by
  have constants : rescale (-1 : S) (C x) = C x := by
    apply PowerSeries.ext
    intro n
    cases n <;> simp [coeff_rescale, coeff_C]
  unfold dual
  rw [line, map_mul, map_sub, map_one, map_mul, rescale_neg_one_X, constants,
    neg_mul, sub_neg_eq_add]

/-- The difference of the two line corrections removes all lower terms. -/
theorem dual_excess (x : S) (F U : S⟦X⟧)
    (line : F = (1 - X * C x) * U) :
    dual U * series x + dual U * series x =
      dual F * series x + dual U := by
  have I : (X * C x) * series x + 1 = series x := by
    have h := series_left x
    rw [sub_mul, one_mul] at h
    rw [← h]
    ring
  rw [dual_line x F U line, mul_right_comm (1 + X * C x), add_mul, one_mul]
  calc
    _ = (series x + series x) * dual U := by ring
    _ = _ := by rw [← add_one_mul (series x + X * C x * series x), add_assoc, I]

end NodeGysin
