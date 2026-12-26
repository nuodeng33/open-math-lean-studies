module

public import TensorFrontiers.TR10.Cubic.Upper.Tables

/-! Construct both primitives on every tetrahedron from finite edge data. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type} [Fintype γ]

def primary (base : κ → α) (f : γ → α → α → ℂ) (a : γ) (u : κ) (v : α) :=
  f a (base u) v

def secondary (base : κ → α) (f b : γ → α → α → ℂ) (a : γ) (u : κ) (v : α) :=
  (∑ d, f d (base u) v) * f a (base u) v / 2 - b a (base u) v

/-- Cochains on the exterior are extended by zero on edges at the new vertices.
The chosen base of each tetrahedron is an ordinary vertex of it. -/
structure Cochains (p : κ → α → ℂ) (tag : α → Option γ) (base : κ → α)
    (f b : γ → α → α → ℂ) : Prop where
  center : ∀ u, p u (base u) ≠ 0 ∧ tag (base u) = none
  closed : ∀ a u o i j, p u o ≠ 0 → p u i ≠ 0 → p u j ≠ 0 →
    tag o = none → tag i ≠ some a → tag j ≠ some a →
    f a o j - f a o i = f a i j
  alternating : ∀ a u o i j, p u o ≠ 0 → p u i ≠ 0 → p u j ≠ 0 →
    tag o = none → tag i = none → tag j = none →
    b a i j - b a o j + b a o i =
      ((∑ e, f e o i) * f a i j - f a o i * (∑ e, f e i j)) / 2
  normalized : ∀ i j, (∑ a, b a i j) = 0
  separate : ∀ u i j a d, tag i = some a → tag j = some d → a ≠ d →
    p u i ≠ 0 → p u j = 0
  collar : ∀ i a, (∃ u j, p u i ≠ 0 ∧ p u j ≠ 0 ∧ tag j = some a) →
    ∀ t, p t i ≠ 0 → ∀ v, p t v ≠ 0 →
    (∀ e, b e (base t) v = 0) ∧ ∀ e, e ≠ a → f e (base t) v = 0

variable {p : κ → α → ℂ} {tag : α → Option γ} {f b : γ → α → α → ℂ}
  {base : κ → α}

theorem Cochains.tables (H : Cochains p tag base f b) :
    Tables p tag (primary base f) (secondary base f b) f b := by
  refine ⟨?_, ?_, ?_, H.separate, ?_⟩
  · intro a u i j hi hj hti htj
    exact H.closed a u (base u) i j (H.center u).1 hi hj (H.center u).2 hti htj
  · intro a u i j hi hj hti htj
    have h₁ (d : γ) : f d (base u) j - f d (base u) i = f d i j :=
      H.closed d u (base u) i j (H.center u).1 hi hj (H.center u).2
        (by simp [hti]) (by simp [htj])
    have h₂ := H.alternating a u (base u) i j (H.center u).1 hi hj (H.center u).2 hti htj
    have h₃ : (∑ d, f d (base u) j) =
        (∑ d, f d i j) + ∑ d, f d (base u) i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => sub_eq_iff_eq_add.mp (h₁ d)
    unfold primary secondary
    rw [h₃, sub_eq_iff_eq_add.mp (h₁ a)]
    linear_combination h₂
  · intro u i _ _
    unfold primary secondary
    simp only [Finset.sum_sub_distrib, H.normalized, div_eq_mul_inv, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  intro i a ha u hu v hv
  obtain ⟨hβ,hf⟩ := H.collar i a ha u hu v hv
  constructor
  · unfold primary secondary
    rw [Fintype.sum_eq_single a (fun d hd => hf d hd), hβ a]
    ring
  intro e he
  simp [primary, secondary, hf e he, hβ]

/-- A condition on the column span ensuring that the core tensor has no
contraction in a direction annihilating all the original columns. -/
def PreservesSpan [Fintype α] (p : κ → α → ℂ) (P : γ → α → α → ℂ) : Prop :=
  ∀ x, (∀ t, p t ⬝ᵥ x = 0) → ∀ a v, (∑ i, P a i v * x i) = 0

variable [Fintype α] {P : γ → α → α → ℂ}

theorem PreservesSpan.variation_zero (H : PreservesSpan p P) (g : γ → κ → α → ℂ)
    {x : α → ℂ} (hx : ∀ t, p t ⬝ᵥ x = 0) (u : κ) : variation P p g u ⬝ᵥ x = 0 := by
  simp only [dotProduct,variation,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  calc
    _ = p u v * g a u v * (∑ i, P a i v * x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [H x hx, mul_zero]

theorem PreservesSpan.supported [Fintype κ] (H : PreservesSpan p P) (c : κ → ℂ)
    (h w : γ → κ → α → ℂ) :
    Normalize.Supported (core c p (variation P p h) (variation P p w)) p := by
  apply core_supported
  intro x hx u
  exact ⟨H.variation_zero h hx u, H.variation_zero w hx u⟩

end TensorFrontiers.TR10.Cubic.Upper
