import ThickMass
import ThickTransfer

/-! Vertical multiplicities and the unique remaining component. -/
namespace ThickWinner
open Finset

theorem vertical {m d e C b s : ℕ}
    (he : 0 < e) (cost : b*s*d ≤ C*e)
    (size : 8*C*e < d*(m*d))
    (width : (8*C)^2*e < (m*d)^2)
    (cut : s < d → s^2 < e → False) : 8*b ≤ m := by
  by_contra! high
  have h : s*(m*d) ≤ 8*C*e := by
    calc
      _ ≤ s*(8*b*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ high.le)
      _ = 8*(b*s*d) := by ring
      _ ≤ 8*(C*e) := Nat.mul_le_mul_left _ cost
      _ = _ := by ring
  apply cut (Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h size))
  apply Nat.lt_of_mul_lt_mul_right (a := (m*d)^2)
  calc
    _ = (s*(m*d))*(s*(m*d)) := by ring
    _ ≤ (8*C*e)*(8*C*e) := Nat.mul_le_mul h h
    _ = e*((8*C)^2*e) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left width he

theorem separate {J : Type*} {S d e : ℕ} (size : S*d < 2*e)
    (weight : J → ℕ) (one : ∀ j, e ≤ weight j * d)
    (many : ∀ i j, i ≠ j → weight i + weight j ≤ S) : ∀ i j : J, i = j := by
  classical
  intro i j
  by_contra hij
  have both := (Nat.mul_le_mul_right d (many i j hij)).trans_lt size
  rw [Nat.add_mul] at both
  have := one i
  have := one j
  omega

theorem winner {J R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {a k S H e d C : ℕ}
    (low : ∀ l, l ≤ S → l ≤ a+1 →
        (∑ i ∈ range l, (a-i+(k+1)).choose (k+1)) ≤ H)
    (high : H ≤ e * ∑ i ∈ range (a/d+1), (a-i*d+k).choose k)
    (coarse : 4*(a+(k+1)+(k+1)*d) ≤ 3*(a+(k+1))*C)
    (small : 4*(k+1)*(C*e) < a*d) (he : 0 < e)
    (big : 4*((k+1)*d) ≤ a+(k+1))
    (weight : J → ℕ) (one : ∀ j, e ≤ weight j * d)
    (many : ∀ i j, i ≠ j → weight i + weight j ≤ S)
    (ρ : M →ₗ[R] N) (f : R) (θ : M) (b t : ℕ)
    (I : ℕ → R → Prop) (W : J → R → Prop)
    (hunit : ¬ I t 1)
    (hker : ∀ x, ρ x = 0 → f^b • x = 0)
    (hθ : ∀ y, y • θ = 0 → I (t+2*b) y)
    (step : ∀ j y, I (j+1) (y*f) → I j y)
    (visible : ∀ g, (∀ w, W w g) → (g * f^b) • ρ θ = 0) :
    ∃ j, (∀ i, i = j) ∧ (∀ g, W j g → I t g) := by
  have bound := (ThickMass.mass low high coarse small he).2 big
  have uniq := separate bound weight one many
  obtain ⟨⟨j⟩,keep⟩ := ThickSignal.branch ρ f θ b t I W hunit hker hθ step visible
  refine ⟨j,fun i => uniq i j,fun g hg => keep g ?_⟩
  intro i
  rwa [uniq i j]

end ThickWinner
