module

public import LogRank.WillowGeneral
public import LogRank.WillowRatio

/-! Price-sensitive communication bounds with the square-root leading coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Real Matrix LogRankConjecture Filter
variable {c M θ : ℝ}

/-- Price-sensitive bound for the original sign matrix. The rank is the
ordinary real rank of the bit matrix. -/
theorem price (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ A : ℝ, Blend.Price (Paths.signed f) A →
          let R := 2+log ((r:ℝ)+1)
          let T := 2+log (A^2+1)
          (detCommComplexity f:ℝ)+1 ≤ exp (C*√R + c*√(T*log T)) := by
  obtain ⟨C,hC,ht⟩ := leading hc
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hf A hA R T
  exact (Real.log_le_iff_le_exp (by positivity)).mp (ht r X Y f hf A (affordable hA))

/-- Every input restriction may choose a separate factorization on half
of its rows and half of its columns. -/
theorem growth (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hc : √(8*θ) < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r → ∀ A : ℝ, Affordable f A → A^2 ≤ M*(r:ℝ)^θ →
        (detCommComplexity f:ℝ)+1 ≤ exp (c*√(log (r:ℝ)*log (log (r:ℝ)))) := by
  obtain ⟨a,b,ha,hb,hab⟩ := ratio hc
  obtain ⟨C,_,ht⟩ := leading ha
  filter_upwards [absorb hθ hM ((sqrt_nonneg _).trans_lt ha) hb hab C]
    with r hr X Y _ _ f hf A hA hp
  exact (Real.log_le_iff_le_exp (by positivity)).mp ((ht r X Y f hf A hA).trans (hr A hp))

universe u v w

theorem growth_all (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hc : √(8*θ) < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ r →
        ∀ A : ℝ, Supported f A → A^2 ≤ M*(r:ℝ)^θ →
          (detCommComplexity f:ℝ)+1 ≤ exp (c*√(log (r:ℝ)*log (log (r:ℝ)))) := by
  filter_upwards [growth hθ hM hc] with r hr X Y _ _ f hf A hA hp
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  exact hA.bound hf (fun I J _ _ g hg hs =>
    (Real.log_le_iff_le_exp (by positivity)).mpr (hr I J g hg A hs hp))

/-- The dimension of the witnessing factorization is arbitrary. -/
theorem factors_growth (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hc : √(8*θ) < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ r →
        ∀ A : ℝ, A^2 ≤ M*(r:ℝ)^θ →
        ∀ (H : Type w) [Fintype H] (x : X → H → ℝ) (y : Y → H → ℝ),
          (∀ i, x i ⬝ᵥ x i ≤ 1) → (∀ j, y j ⬝ᵥ y j ≤ A^2) →
          (∀ i j, x i ⬝ᵥ y j = if f i j then -1 else 1) →
            (detCommComplexity f:ℝ)+1 ≤ exp (c*√(log (r:ℝ)*log (log (r:ℝ)))) := by
  filter_upwards [growth_all.{u,v} hθ hM hc] with r hr X Y _ _ f hf A hA H _ x y hx hy hxy
  exact hr X Y f hf A (supported_of_factors x y hx hy hxy) hA

end LogRank.Willow
