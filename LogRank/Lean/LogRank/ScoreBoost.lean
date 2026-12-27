module

public import LogRank.ScoreMenus

/-!
If each cell has a multiplicative gap, a single common power
wins the aggregate test. There is no global normalization of
the losing scores.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {G : Bool → X → Y → ℝ} {k r B : ℕ}

def Margin (f : X → Y → Bool) (G : Bool → X → Y → ℝ) (B : ℕ) : Prop :=
  ∀ x y, 1 ≤ G (f x y) x y ∧ 0 ≤ G (!(f x y)) x y ∧
    ((B:ℝ)+1)*G (!(f x y)) x y ≤ B*G (f x y) x y

private theorem boost (hB : 0 < B) : (2:ℝ) ≤ (1+1/(B:ℝ))^B := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hx : (-2:ℝ) ≤ 1/(B:ℝ) := by linarith [one_div_pos.mpr hb]
  apply le_trans _ (one_add_mul_le_pow hx B)
  rw [mul_one_div,div_self hb.ne']
  norm_num

private theorem win_power {u v : ℝ} (hB : 0 < B) (hu : 0 ≤ u)
    (hv : ((B:ℝ)+1)*u ≤ B*v) (r : ℕ) :
    2*(r:ℝ)*u^(B*(height r+1)) ≤ v^(B*(height r+1)) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have he : (1+1/(B:ℝ))*u ≤ v := by
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,mul_add,mul_one,mul_one_div,div_self hb.ne']
    exact hv
  have h₁ : (2:ℝ)*r ≤ 2^(height r+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (lt_two_height r).le) (by norm_num)
  have h₂ : (2:ℝ)*r ≤ (1+1/(B:ℝ))^(B*(height r+1)) := by
    rw [pow_mul]
    exact h₁.trans (pow_le_pow_left₀ (by norm_num) (boost hB) _)
  apply (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hu _)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

theorem Margin.wins (h : Margin f G B) (hB : 0 < B) (r : ℕ) :
    Wins f G r (B*(height r+1)) := by
  let t := B*(height r+1)
  have hu : rowCost G f t true = ∑ x, ∑ y, G (f x y) x y ^ t := rfl
  have hv : rowCost G f t false = ∑ x, ∑ y, G (!(f x y)) x y ^ t := rfl
  change (Fintype.card X:ℝ)*Fintype.card Y ≤ rowCost G f t true ∧
    2*r*rowCost G f t false ≤ rowCost G f t true ∧ 0 ≤ rowCost G f t false
  rw [hu,hv]
  refine ⟨?_,?_,?_⟩
  · rw [show (Fintype.card X:ℝ)*Fintype.card Y =
        ∑ _x : X, ∑ _y : Y, (1:ℝ) by simp]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => one_le_pow₀ (h x y).1
  · simp only [mul_sum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      win_power hB (h x y).2.1 (h x y).2.2 r
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => pow_nonneg (h x y).2.1 _

theorem Margin.drop [Nonempty X] [Nonempty Y] (h : Margin f G B)
    (hp : 0 < B) (hc : ∀ b, Cost (G b) ((2:ℝ)^k))
    (hr : (bitMatrix f).rank ≤ r) (hu : 4 ≤ r) :
    Drop f r (k*(B*(height r+1))+6) ∨
      Drop (Function.swap f) r (k*(B*(height r+1))+6) :=
  (h.wins hp r).drop hc hr hu

end LogRank.Positive
