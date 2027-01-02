import OuterCombine

noncomputable section
namespace Outer

variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem two (p n : I) (hne : p ≠ n) (h : I → A → ℤ) (q : I → A)
    (hp : h p (q p) = 1) (hn : h n (q n) = -1)
    (others : ∀ i, i ≠ p → i ≠ n → h i (q i) = 0) :
    (∑ i, (h i (q i)).natAbs) = 2 := by
  have tab : ∀ i, (h i (q i)).natAbs =
      (if i = p then 1 else 0) + (if i = n then 1 else 0) := by
    intro i
    by_cases h₁ : i = p
    · subst i
      simp [hp,hne]
    by_cases h₂ : i = n
    · subst i
      simp [hn,h₁]
    simp [others i h₁ h₂,h₁,h₂]
  simp_rw [tab, Finset.sum_add_distrib]
  simp

theorem square (R : ℝ) (radius : 0 ≤ R)
    (m : J → ℝ) (h : I → A → ℤ) (flip : I → A → A)
    (opp : ∀ i x, h i (flip i x) = - h i x)
    (F : J → I → A → ℂ)
    (same : ∀ j i x, ‖F j i (flip i x)‖ = ‖F j i x‖)
    (readout : ∀ j (q : I → A),
      R ^ (∑ i, h i (q i)).natAbs * ‖∏ i, F j i (q i)‖ ≤ m j)
    (q : I → A) (b : ℝ) (hit : b ≤ ‖∑ j, ∏ i, F j i (q i)‖)
    (p n : I) (hne : p ≠ n)
    (hp : h p (q p) = 1) (hn : h n (q n) = -1)
    (others : ∀ i, i ≠ p → i ≠ n → h i (q i) = 0) :
    R ^ 2 * b ≤ ∑ j, m j := by
  rw [← two p n hne h q hp hn others]
  exact common R radius m h flip opp F same readout q b hit

end Outer
