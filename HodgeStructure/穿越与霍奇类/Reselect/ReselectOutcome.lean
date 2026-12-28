import ReselectForced

open Finset
open scoped Classical
noncomputable section
namespace Reselection

open PoleSequence (large_mul)

open PoleSequence

variable {K : Type*} [Field K] {g : OrderFn K} {M : ℕ}
variable {A : ℕ → Set (ℕ → ℕ)} {Q L D : ℕ} {n m : ℕ} {f : ℕ → ℕ}


/-- Only the uniform late-attainment hypothesis is extrinsic to the
prefix, equation, positivity and linear bound data. The cost and
maximum-ratio optimizations can be performed independently. -/
theorem Certified.outcome (h : Certified g A Q L D M) :
    (∀ n ≥ Q, cheapest A n < cheapest A (n+L)) ∧
    (∀ W ≥ L, ∃ N ≥ Q, ∀ n ≥ N, ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ n < j+L ∧
      ∀ f ∈ A n, rate f n = best A n →
        ∀ i : ℕ, i ≤ n → n < i+W → (rate f n*i = f i ↔ i = j)) ∧
    ∃ a b H N : ℕ, 0 < a ∧ 0 < b ∧ b ≤ L ∧ 0 < H ∧
      target A Q = (a:ℝ)/b ∧
      (∀ ε : ℝ, 0 < ε → ∃ T, ∀ n ≥ T, |n*(target A Q-best A n) - (H:ℝ)/b| < ε) ∧
      ∀ n ≥ N,
        b*cheapest A n+H ≤ a*n ∧ a*n ≤ b*cheapest A n+H+a*(L-1) ∧
        ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ n < j + L ∧ (b:ℝ)*best A n*j + H = (a:ℝ)*j := by
  exact ⟨fun _ hn => h.into.increasing hn h.paid,h.into.forced,h.into.tube⟩


end Reselection
end
