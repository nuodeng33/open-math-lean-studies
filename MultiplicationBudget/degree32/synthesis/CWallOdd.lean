import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace MF25.CWallOdd

/-- Nonfixed points occur in pairs, so an odd finite set has a fixed point. -/
theorem odd_fixed_point {α : Type*} [Fintype α] (σ : α → α)
    (hi : Function.Involutive σ) (ho : Odd (Fintype.card α)) : ∃ x, σ x = x := by
  classical
  let f : Function.End α := σ
  have hpow : f ^ (2 ^ (1 : ℕ) : ℕ) = 1 := by
    rw [pow_one, sq]
    funext x
    exact hi x
  have hmod : Fintype.card α % 2 = Fintype.card (Function.fixedPoints f) % 2 :=
    Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hpow
  rw [Nat.odd_iff] at ho
  have hpos : 0 < Fintype.card (Function.fixedPoints σ) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, ho] at hmod
    exact one_ne_zero hmod
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨x.val, x.property⟩

theorem fixed_point_407 {α : Type*} [Fintype α] (σ : α → α)
    (hi : Function.Involutive σ) (hc : Fintype.card α = 407) : ∃ x, σ x = x :=
  odd_fixed_point σ hi (by rw [hc]; exact ⟨203, rfl⟩)

/-- The three coordinates of the solution are β, Y5 and Y3, respectively.
The translated coordinates are written directly as Yi + bi. -/
theorem unique_lift (Y6 b6 b5 b3 T6 T5 T3 : ℝ) (ht : T6 ≠ 0) :
    ∃! z : ℝ × ℝ × ℝ, Y6 + b6 = z.1*T6 ∧
      z.2.1 + b5 = z.1*T5 ∧ z.2.2 + b3 = z.1*T3 := by
  let β := (Y6 + b6)/T6
  refine ⟨(β, β*T5 - b5, β*T3 - b3), ?_, ?_⟩
  · exact ⟨(div_mul_cancel₀ _ ht).symm, sub_add_cancel _ _, sub_add_cancel _ _⟩
  · rintro ⟨z, y5, y3⟩ ⟨h6, h5, h3⟩
    have hz : z = β := (eq_div_iff ht).mpr h6.symm
    have hy5 : y5 = z*T5 - b5 := eq_sub_iff_add_eq.mpr h5
    have hy3 : y3 = z*T3 - b3 := eq_sub_iff_add_eq.mpr h3
    rw [hy5, hy3, hz]

theorem fixed_point_1251 {α : Type*} [Fintype α] (σ : α → α)
    (hi : Function.Involutive σ) (hc : Fintype.card α = 1251) : ∃ x, σ x = x :=
  odd_fixed_point σ hi (by rw [hc]; exact ⟨625, rfl⟩)

theorem count_1251 (n : ℕ) (hl : 1251 ≤ n) (hu : (n+1)*120 ≤ 150240) :
    n = 1251 := by omega

theorem unique_ratio (f g r w : ℝ) (hr : r ≠ 0) (he : g*r - f*w = 0) :
    ∃! β : ℝ, f = β*r ∧ g = β*w := by
  refine ⟨f/r, ⟨(div_mul_cancel₀ _ hr).symm, ?_⟩, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hr]
    exact sub_eq_zero.mp he
  · intro β h
    exact (eq_div_iff hr).mpr h.1.symm

#print axioms fixed_point_1251
#print axioms count_1251
#print axioms unique_ratio
#print axioms odd_fixed_point
#print axioms fixed_point_407
#print axioms unique_lift

end MF25.CWallOdd
