module

public import Pools.Mask

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J T Ω : Type} [DecidableEq J] [DecidableEq T]
  [Fintype J] [Fintype T] [Fintype Ω]
  {Y : Ω → ℕ} {φ : (J → ℕ) → ℝ} {b w : ℝ}

structure Resilient (Y : Ω → ℕ) (φ : (J → ℕ) → ℝ) (b w : ℝ) : Prop where
  positive : 0 ≤ b
  nonneg : ∀ z, 0 ≤ φ z
  bound : ∀ (B : Finset J) (g : J → ℕ),
    (𝔼 x, φ (masked Y B g x)) ≤ b*w^B.card

lemma Resilient.empty (h : Resilient Y φ b w) :
    (𝔼 x : J → Ω, φ (Y ∘ x)) ≤ b := by
  have he (x : J → Ω) : masked Y ∅ (fun _ => 0) x = Y ∘ x := by funext j;simp [masked]
  simpa only [he,card_empty,pow_zero,mul_one] using h.bound ∅ (fun _ => 0)

lemma Resilient.double (h : Resilient (doubled Y) φ b w)
    (B : Finset J) (g : J → ℕ) :
    (𝔼 x : J × Bool → Ω, φ (masked (doubled Y) B g (Function.curry x))) ≤ b*w^B.card := by
  rw [Fintype.expect_equiv (Equiv.curry J Bool Ω) (fun x => φ (masked (doubled Y) B g (Function.curry x)))
    (fun x => φ (masked (doubled Y) B g x)) (fun _ => rfl)]
  exact h.bound _ _

/-- Pull a sparse terminal test back through a fixed set of parent
indices. An index collision exposes at most two additional coordinates. -/
theorem Resilient.pull [Nonempty Ω] (h : Resilient (doubled Y) φ b w) (cost : 1 ≤ w)
    (p : J × Bool → T) :
    Resilient Y (fun y => φ (together p y)) (b*(w^2)^loss p) w := by
  have pb := h.positive
  have pw : 0 ≤ w := zero_le_one.trans cost
  refine ⟨by positivity,fun _ => h.nonneg _,?_⟩
  intro B g
  rw [resample (free_inj p B) (fun x => φ (together p (masked Y B g x)))]
  apply avg_le
  intro x
  simp only [refreshed]
  apply (h.double ..).trans
  rw [mul_assoc,←pow_mul,←pow_add,add_comm (2*loss p)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ cost (mark_count ..)) pb

end
end MultiplicationBudget.Pools
