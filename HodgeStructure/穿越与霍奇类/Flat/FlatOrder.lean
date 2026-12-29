import FlatSharp
import Mathlib.RingTheory.PowerSeries.Order

open PowerSeries Finset
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace FlatMotion

/-- The order of the pair is e, with no constraint on its later coefficients. -/
def Starts (p : Germ) (e : ℕ) : Prop :=
  (∀ i < e, coeff i p.val.1 = 0 ∧ coeff i p.val.2 = 0) ∧
  (coeff e p.val.1 ≠ 0 ∨ coeff e p.val.2 ≠ 0)

variable {p : Germ} {M N e u : ℕ}

theorem starts_some (p : Germ) : ∃ e, Starts p e := by
  have h : ∃ n, coeff n p.val.1 ≠ 0 ∨ coeff n p.val.2 ≠ 0 := by
    by_contra! h
    exact p.property.2.2.elim
      (fun hne => hne (by ext i; simp [(h i).1]))
      (fun hne => hne (by ext i; simp [(h i).2]))
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  intro i hi
  simpa using (Nat.find_min h hi)

theorem coeff_eqn (p : Germ) (a : ℂ) (i : ℕ) :
    coeff i (eqn p a) = coeff i p.val.2 - a * coeff i p.val.1 := by
  rw [eqn, map_sub, coeff_C_mul]

theorem before (h : Starts p e) (a : ℂ) (m : ℕ) (hm : m < e) :
    coeff m (eqn p a) = 0 := by
  rw [coeff_eqn, (h.1 m hm).1, (h.1 m hm).2, mul_zero, sub_zero]

theorem nonvertical (h : Starts p e) (a : ℂ) (ha : coeff e (eqn p a) = 0) :
    coeff e p.val.1 ≠ 0 := by
  intro hx
  rw [coeff_eqn, hx, mul_zero, sub_zero] at ha
  exact h.2.elim (fun h' => h' hx) (fun h' => h' ha)

theorem tangent_unique (h : Starts p e) {i j : Fin M}
    (hi : coeff e (eqn p (slope i)) = 0) (hj : coeff e (eqn p (slope j)) = 0) :
    i = j := by
  have hn := nonvertical h _ hi
  rw [coeff_eqn, sub_eq_zero] at hi hj
  exact Fin.ext (Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hn (hi.symm.trans hj)))

theorem times (b a : ℕ) (v : ℕ∞) :
    (↑((b+1) * a) : ℕ∞) ≤ (b+1) • v ↔ (a : ℕ∞) ≤ v := by
  rw [nsmul_eq_mul, Nat.cast_mul]
  refine ⟨fun h => ?_, fun h => mul_le_mul_right h _⟩
  by_contra! ht
  obtain ⟨n,rfl,_⟩ := ENat.le_natCast_iff.mp ht.le
  rw [← Nat.cast_mul, ← Nat.cast_mul, ENat.natCast_le_natCast] at h
  exact (ENat.natCast_lt_natCast.mp ht).not_ge (Nat.le_of_mul_le_mul_left h (by omega))

def muls (F : Fin M → Finset (Fin N)) (i : Fin N) : Finset (Fin M) :=
  univ.filter (fun r => i ∈ F r)

theorem price (F : Fin M → Finset (Fin N)) (b : ℕ) (p : Germ) (i : Fin N) (a : ℕ) :
    (↑((b+1) * a) : ℕ∞) ≤ order (test F b p i) ↔
      (a : ℕ∞) ≤ ∑ j ∈ muls F i, order (eqn p (slope j)) := by
  rw [test, order_pow, order_prod, times]
  rfl

theorem ordinary (h : Starts p e) (J : Finset (Fin M))
    (hne : ∀ j ∈ J, coeff e (eqn p (slope j)) ≠ 0) :
    ∑ j ∈ J, order (eqn p (slope j)) = ↑(J.card * e) := by
  calc
    _ = ∑ _ ∈ J, (e : ℕ∞) := sum_congr rfl fun j hj =>
      order_eq_nat.mpr ⟨hne j hj,before h _⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_mul]

end FlatMotion
end