module

public import LogRank.MarginalRoom

/-! Every new law fits the remaining marginal budgets. Its density
is also bounded relative to the product of the two target laws,
which may vanish at some inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    {u v : X → Y → ℝ} {A : Finset X} {D : Finset Y} {f : X → Y → Bool} {B H J : ℕ}

omit [Fintype X] in
theorem through_sum [Nonempty Y] (w : Y → ℝ) (n : ℝ)
    (hw : ∀ y, n * Fintype.card Y * w y ≤ J) : n * (∑ y, w y) ≤ J := by
  have h := sum_le_sum (s := univ) (fun y _ => hw y)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_comm n,mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem Packet.row_cap [Nonempty Y] (h : Packet f H J A D v) (x : X) :
    (Fintype.card X:ℝ)*row v x ≤ J := through_sum _ _ (h.bounded x)

theorem Packet.col_cap [Nonempty X] (h : Packet f H J A D v) (y : Y) :
    (Fintype.card Y:ℝ)*col v y ≤ J := by
  apply through_sum
  intro x
  rw [mul_comm (Fintype.card Y:ℝ)]
  exact h.bounded x y

theorem Packet.fits [Nonempty X] [Nonempty Y] (h : Packet f H J A D v) (hj : 0 < J)
    (hp : Prior p B) (hq : Prior q B) (hu : ∀ x y, 0 ≤ u x y)
    (hr : ∀ x, row u x ≤ (B:ℝ)*J*p x) (hc : ∀ y, col u y ≤ (B:ℝ)*J*q y)
    (ha : ∀ x ∈ A, (J:ℝ) ≤ (Fintype.card X:ℝ) * ((B:ℝ)*J*p x-row u x))
    (hd : ∀ y ∈ D, (J:ℝ) ≤ (Fintype.card Y:ℝ) * ((B:ℝ)*J*q y-col u y)) :
    (∀ x, row (u+v) x ≤ (B:ℝ)*J*p x) ∧ (∀ y, col (u+v) y ≤ (B:ℝ)*J*q y) ∧
      ∀ x y, v x y ≤ (J:ℝ)*(B:ℝ)^2*(p x*q y) := by
  refine ⟨fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · have ht : row (u+v) x = row u x + row v x := by simp [row,sum_add_distrib]
    rw [ht]
    by_cases hx : x ∈ A
    · exact add_le_of_le_sub_left (le_of_mul_le_mul_left ((h.row_cap x).trans
        (ha x hx)) (by positivity))
    rw [show row v x = 0 from sum_eq_zero fun y _ => h.left x y hx,add_zero]
    exact hr x
  · have ht : col (u+v) y = col u y + col v y := by simp [col,sum_add_distrib]
    rw [ht]
    by_cases hy : y ∈ D
    · exact add_le_of_le_sub_left (le_of_mul_le_mul_left ((h.col_cap y).trans
        (hd y hy)) (by positivity))
    rw [show col v y = 0 from sum_eq_zero fun x _ => h.right x y hy,add_zero]
    exact hc y
  have hz := mul_nonneg (hp.pos x) (hq.pos y)
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ D
    · have he := compare_prior (r := row u) (sum_nonneg fun y _ => hu x y) hj (ha x hx)
      have he' := compare_prior (r := col u) (sum_nonneg fun x _ => hu x y) hj (hd y hy)
      apply le_of_mul_le_mul_left _ (area_pos X Y)
      apply (h.bounded x y).trans
      exact (le_mul_of_one_le_right (Nat.cast_nonneg J) (one_le_mul_of_one_le_of_one_le he he')).trans_eq
        (by unfold area; ring)
    rw [h.right x y hy]
    positivity
  rw [h.left x y hx]
  positivity

end LogRank.Coupling
