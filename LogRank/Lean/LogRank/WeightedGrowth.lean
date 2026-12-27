module

public import LogRank.BooleanDimension

/-!
A truncated generating function at 1/2, scaled to an integer.
The lower estimate uses a single split at a time. It needs no
term order, interpolation over an infinite set or division.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth

def weight (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | k+1 => 2 * weight a k + a (k+1)

theorem monotone {a b : ℕ → ℕ} (h : ∀ j, a j ≤ b j) (k : ℕ) :
    weight a k ≤ weight b k := by
  induction k with
  | zero => exact h 0
  | succ k ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (h _)

theorem split_lower {a b c : ℕ → ℕ} (h₀ : a 0 ≤ c 0)
    (hs : ∀ j, a (j+1)+b j ≤ c (j+1)) (k : ℕ) :
    weight a (k+1) + weight b k ≤ weight c (k+1) := by
  induction k with
  | zero =>
    simp only [weight]
    have := hs 0
    omega
  | succ k ih =>
    rw [weight.eq_2 a (k+1),weight.eq_2 b k,weight.eq_2 c (k+1)]
    have := hs (k+1)
    omega

theorem split_upper {a b c : ℕ → ℕ} (h₀ : c 0 ≤ a 0)
    (hs : ∀ j, c (j+1) ≤ a (j+1)+b j) (k : ℕ) :
    weight c (k+1) ≤ weight a (k+1) + weight b k := by
  induction k with
  | zero =>
    simp only [weight]
    have := hs 0
    omega
  | succ k ih =>
    rw [weight.eq_2 c (k+1),weight.eq_2 a (k+1),weight.eq_2 b k]
    have := hs (k+1)
    omega

theorem two_sons {u v n m k w : ℕ} (hu : 4^k * n ≤ u^2) (hv : 4^k*m ≤ v^2)
    (he : m ≤ n) (hw : 2*u+v ≤ w) : 4^(k+1)*(n+m) ≤ w^2 := by
  have h : 4^k*m ≤ u*v := by
    rcases le_total u v with h|h
    · rw [pow_two] at hu
      exact ((Nat.mul_le_mul_left _ he).trans hu).trans (Nat.mul_le_mul_left _ h)
    rw [pow_two] at hv
    exact hv.trans (Nat.mul_le_mul_right _ h)
  apply le_trans _ (Nat.pow_le_pow_left hw 2)
  rw [pow_succ]
  nlinarith only [hu,h,Nat.zero_le (v^2)]

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] {V : Space X}

def series (V : Space X) := fun i : ℕ => dim (V^i)

omit [Fintype A] in
theorem branch (l : A → X) (r : B → X) {v : X → ℝ} (hv : v ∈ V)
    (hl : ∀ x, v (l x) = 0) (hr : ∀ y, v (r y) = 1) (k : ℕ) :
    2 * weight (series (pull l V)) k + weight (series (pull r V)) k ≤
      weight (series V) (k+1) := by
  have hh : series (pull l V) 0 ≤ series V 0 := by
    unfold series
    rw [← pull_pow]
    exact dim_pull _ _
  refine le_trans (Nat.add_le_add_right ?_ _) (split_lower hh (cost_cut l r hv hl hr) k)
  rw [weight]
  exact Nat.le_add_right _ _

end LogRank.BinaryGrowth
