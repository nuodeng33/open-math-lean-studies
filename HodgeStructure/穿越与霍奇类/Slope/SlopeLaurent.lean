import SlopeComplete
import Mathlib.RingTheory.HahnSeries.Summable

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

/-- Order of the local parameter u on K((u)), using the Hahn
realization with integer exponents. -/
def laurent (K : Type*) [Field K] [CharZero K] : OrderFn (HahnSeries ℤ K) where
  ord := HahnSeries.order
  mul := fun hx hy => HahnSeries.order_mul hx hy
  add := fun _ _ ha => HahnSeries.min_order_le_order_add ha
  constants := by
    intro i n h
    rw [← HahnSeries.single_zero_natCast,← HahnSeries.single_zero_natCast,
      ← HahnSeries.single_sub,HahnSeries.order_single]
    exact sub_ne_zero.mpr (Nat.cast_injective.ne h)

theorem laurent_charZero [CharZero K] : CharZero (HahnSeries ℤ K) := by
  constructor
  intro m n h
  rw [← HahnSeries.single_zero_natCast,← HahnSeries.single_zero_natCast] at h
  exact Nat.cast_injective (R := K) (HahnSeries.single_injective 0 h)

/-- From a monic scalar equation over K[[u,t]], reducing to a power
of the unknown at the closed point, and any single positive coefficient
pole. The width and the positive integral defect are outputs. -/
theorem fixed_window [CharZero K] (f : PowerSeries (HahnSeries ℤ K))
    (hf : (laurent K).Root f) (hp : ∃ n, 0 < (laurent K).poles f n) :
    let d := (laurent K).poles f
    ∃ a b H l n : ℕ, 0 < a ∧ 0 < b ∧ b ≤ l ∧ 0 < H ∧
      sSup (rates d) = (a:ℝ)/b ∧ Line d a b H l n := by
  let _ : CharZero (HahnSeries ℤ K) := laurent_charZero
  exact (laurent K).root_line hf hp

end PoleSequence
end
