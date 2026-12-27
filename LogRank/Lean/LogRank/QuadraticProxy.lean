module

public import LogRank.RootProjection

/-! The entropy witness sees every signed low-rank proxy through
the product of its real rank and weighted mean square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

omit [Nonempty Y] in
theorem rank_factors (hp : Law p) (hq : Law q) (h : ∀ i, 0 < p i)
    (Z : X → Y → ℝ) (c : ℝ) :
    ∃ (A : X → X → ℝ) (B : X → Y → ℝ), (∑ i, pair (A i) (B i)) = c • Z ∧
      (∑ i, second p (A i)) ≤ ((Matrix.of Z).rank:ℝ) ∧
      (∑ i, second q (B i)) = c^2 * expectation (Z*Z) p q := by
  obtain ⟨P,hP,h₁⟩ := row_projector Z p
  let A i x := P x i / rootProb p x
  let B i y := c * (rootProb p i * Z i y)
  refine ⟨A,B,?_,?_,?_⟩
  · funext x y
    simp only [Finset.sum_apply,pair,Pi.smul_apply,smul_eq_mul,A,B]
    calc
      _ = c/rootProb p x * ∑ i, P x i * (rootProb p i * Z i y) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h₁]; field_simp [(root_pos h x).ne']
  · simp only [weighted_second hp,A,mul_div_cancel₀ _ (root_pos h _).ne']
    rw [sum_comm]
    exact hP
  rw [total_second hp hq]
  simp only [weighted_second hq,B,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

theorem Restrained.quadratic (e : Restrained f b p q H)
    (hp : Law p) (hq : Law q) (h : ∀ x, 0 < p x) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) (Z : X → Y → ℝ) (c : ℝ) :
    2*(H:ℝ)*(c*expectation (Z * residual (bad f b) p q) p q) ≤
      interaction (bad f b) p q * (((Matrix.of Z).rank:ℝ) + c^2 * expectation (Z*Z) p q) := by
  obtain ⟨A,B,he,hs,ht⟩ := rank_factors hp hq h Z c
  have hz := e.factor hp hq h k hi A B
  rw [he,smul_mul_assoc,expect_mul,ht] at hz
  exact hz.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hi.le)

end LogRank.Signal
