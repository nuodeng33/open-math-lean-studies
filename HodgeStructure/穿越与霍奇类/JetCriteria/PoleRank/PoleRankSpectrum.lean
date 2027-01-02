import PoleRankCorrect

namespace PoleRank
open Matrix
variable {ι P J W : Type*}

theorem lowCharge (f e : ℝ) (n : ℤ) (gap : |e| < |f|)
    (v : ℝ) (hit : (f * (n : ℝ) + e) * v = 0) : n = 0 ∨ v = 0 := by
  rcases mul_eq_zero.mp hit with h | h
  · have w : f * (n : ℝ) + e = 0 := h
    left
    by_contra hn
    have a : 1 ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
    have b := le_mul_of_one_le_right (abs_nonneg f) a
    rw [← abs_mul, eq_neg_of_add_eq_zero_left w, abs_neg] at b
    exact (not_le.mpr gap) b
  · exact Or.inr h

def near (x y : ι → ℝ) (δ : ℝ) : Prop := ∀ i, |x i - y i| ≤ δ

structure Chart (ι P J W : Type*) [Fintype ι] where
  x : ι → ℝ
  rows : W → Set (ι → ℤ)
  plane : (ι → ℝ) → P
  fixed : P → W → Prop
  radius : ℝ
  pos : 0 < radius
  closed : ∀ p, (∀ δ : ℝ, 0 < δ → ∃ y, near x y δ ∧ plane y = p) → plane x = p
  base : (ι → ℝ) → ℝ
  shift : (ι → ℝ) → J → ℝ
  charge : (ι → ℝ) → J → ℤ
  amp : (ι → ℝ) → W → J → ℝ
  gap : ∀ y, near x y radius → ∀ i, |shift y i| < |base y|
  eigen : ∀ y, near x y radius → ∀ w, (∀ z ∈ rows w, row z ⬝ᵥ y = 0) →
    ∀ i, (base y * (charge y i : ℝ) + shift y i) * amp y w i = 0
  read : ∀ y, near x y radius → ∀ w, (∀ i, charge y i = 0 ∨ amp y w i = 0) →
    fixed (plane y) w

variable [Fintype ι]

theorem Chart.extract (C : Chart ι P J W) (y : ι → ℝ)
    (h : near C.x y C.radius) (w : W)
    (kill : ∀ z ∈ C.rows w, row z ⬝ᵥ y = 0) : C.fixed (C.plane y) w :=
  C.read y h w fun i => lowCharge _ _ _ (C.gap y h i) _ (C.eigen y h w kill i)

end PoleRank
