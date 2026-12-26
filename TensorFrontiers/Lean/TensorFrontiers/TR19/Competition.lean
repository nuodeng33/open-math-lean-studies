module

public import TensorFrontiers.TR19.Answer
public import TensorFrontiers.TR19.Menu

/-! From the isolated algebraic ratio to the exact fixed-dictionary error. -/

@[expose] public section
set_option autoImplicit false
open StructureCompetition Filter Topology

namespace TensorFrontiers.TR19

open Menu

/-- A single output certificate simultaneously gives the error limit, the
strict gap at every finite budget, and an explicit rate for larger budgets. -/
theorem competition {d : ℕ} (n : Fin d → ℕ) (hd : 3 ≤ d)
    (hn : ∀ i, 2 ≤ n i) (hm : Monotone n) {s : ℝ} (hs : (solve n).Contains s) :
    W_inf (S n) (K n) = Real.sqrt (1 - s) ∧
    (∀ j : ℕ, 1 ≤ j → Real.sqrt (1-s) < W (S n) (K n) j) ∧
    (∀ j : ℕ, 1 ≤ j → (W (S n) (K n) j < 1 ↔ size n ≤ j)) ∧
    (∀ m j : ℕ, 1 ≤ m → budget n m ≤ j →
      W (S n) (K n) j ≤ Real.sqrt (1 - s + (menuConstant n : ℝ) / (m : ℝ)^2)) ∧
    Tendsto (fun j => W (S n) (K n) j) atTop (𝓝 (Real.sqrt (1 - s))) := by
  have hp : ∀ i, 0 < n i := fun i => (by decide : 0 < 2).trans_le (hn i)
  obtain ⟨he,hj,_,ht⟩ := fixed_dictionary n hp ⟨⟨0,by omega⟩,hn _⟩
  rw [((solve_correct n hm hn).2.2.2.2 _).mp hs]
  rw [he] at hj
  exact ⟨he,hj,W_lt_one_iff n hp,W_bound n hp,ht⟩

end TensorFrontiers.TR19
