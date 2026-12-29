import TurnBook
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Nonconstant formal arcs in the plane. Tests are actual products of
linear forms, evaluated before any path or incidence is chosen. -/

open PowerSeries Finset
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace FlatMotion

abbrev R := PowerSeries ℂ

abbrev Germ := {p : R × R // constantCoeff p.1 = 0 ∧ constantCoeff p.2 = 0 ∧
  (p.1 ≠ 0 ∨ p.2 ≠ 0)}

variable {M N : ℕ}

def slope (j : Fin M) : ℂ := j.val

def ray (a : ℂ) : Germ :=
  ⟨(X, C a * X), by simp [X_ne_zero]⟩

instance : Nonempty Germ := ⟨ray 0⟩

def eqn (p : Germ) (a : ℂ) : R := p.val.2 - C a * p.val.1

theorem ray_zero (a : ℂ) : eqn (ray a) a = 0 := sub_self _

theorem unique (p : Germ) {a b : ℂ} (ha : eqn p a = 0)
    (hb : eqn p b = 0) : a = b := by
  have he : p.val.2 = C a * p.val.1 := sub_eq_zero.mp ha
  have hf : p.val.2 = C b * p.val.1 := sub_eq_zero.mp hb
  have hn : p.val.1 ≠ 0 := by
    intro hz
    exact (p.property.2.2.resolve_left (not_not.mpr hz)) (by rw [he, hz, mul_zero])
  exact C_injective (mul_right_cancel₀ hn (he.symm.trans hf))

theorem same (p : Germ) {i j : Fin M}
    (hi : eqn p (slope i) = 0) (hj : eqn p (slope j) = 0) : i = j := by
  exact Fin.ext (Nat.cast_injective (R := ℂ) (unique p hi hj))

variable (F : Fin M → Finset (Fin N)) (b : ℕ)

/-- Evaluate the product on the full arc and take the specified power. -/
def test (p : Germ) (i : Fin N) : R :=
  (∏ j ∈ univ.filter (fun j => i ∈ F j), eqn p (slope j)) ^ (b+1)

def fixed (p : Germ) (i : Fin N) : Prop := test F b p i = 0

theorem fixed_iff (p : Germ) (i : Fin N) :
    fixed F b p i ↔ ∃ j, i ∈ F j ∧ eqn p (slope j) = 0 := by
  unfold fixed test
  rw [pow_eq_zero_iff (by omega : b+1 ≠ 0), Finset.prod_eq_zero_iff]
  simp

theorem closed (i : Fin N) : IsClosed {p | fixed F b p i} := by
  have h : Continuous (fun p => test F b p i) := by
    unfold test eqn
    exact (continuous_finsetProd _ (fun j _ => continuous_subtypeVal.snd.sub
      (continuous_const.mul continuous_subtypeVal.fst))).pow _
  exact isClosed_eq h continuous_const

/-- Every test can be invisible to an arbitrarily long prescribed jet. -/
theorem silent (i : Fin N) (hi : ∃ j, i ∈ F j)
    (p : Germ) (m : ℕ) (hm : m ≤ b) : coeff m (test F b p i) = 0 := by
  obtain ⟨j,hj⟩ := hi
  have hd : X ∣ eqn p (slope j) := by
    rw [X_dvd_iff]
    simp [eqn, p.property.1, p.property.2.1]
  have he : X ∣ ∏ l ∈ univ.filter (fun l => i ∈ F l), eqn p (slope l) :=
    hd.trans (Finset.dvd_prod_of_mem _ (by simp [hj]))
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd he (b+1)) m (by omega)

end FlatMotion
end