module

public import LogRank.ReciprocalLaws

/-! Two equivalent tasks for the original deterministic conjecture.
One requires a single change of law. The other requires two strictly
positive, mutually optimal laws. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

def ReverseTest : Prop :=
  ∃ A t : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ),
      Law p → Law q → (∀ x, 0 < p x) → (∀ y, 0 < q y) →
      2*(div p+div q) ≤ 5 → 0 < interaction (bad f b) p q →
      ∃ u, Law u ∧ relative u p <
        relative q (tiltedLaw q (response f b p q (A*height (bitMatrix f).rank^t) u))

def ReciprocalTest : Prop :=
  ∃ A t : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ),
      Law p → Law q → (∀ x, 0 < p x) → (∀ y, 0 < q y) →
      2*(div p+div q) ≤ 5 → 0 < interaction (bad f b) p q →
      ∃ u v, Reciprocal (scaledResidual f b p q (A*height (bitMatrix f).rank^t)) p q u v ∧
        relative v q < relative p u ∧ relative u p < relative q v

theorem profitable_iff_reverse (hq : Law q) (k : ∀ y, 0 < q y)
    (hi : 0 < interaction (bad f b) p q) :
    ¬ Restrained f b p q H ↔ ∃ u, Law u ∧
      relative u p < relative q (tiltedLaw q (response f b p q H u)) := by
  rw [restrained_iff_transform k hi]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨u,hu,hg⟩ := hn
    exact ⟨u,hu,hg.trans_eq (transform_reverse hq k hu _ _ _ _)⟩
  rintro ⟨u,hu,hg⟩ ht
  exact (not_lt_of_ge (ht u hu)) (hg.trans_eq (transform_reverse hq k hu _ _ _ _).symm)

theorem claim_iff_reverse : Claim ↔ ReverseTest := by
  rw [claim_iff_entropy]
  constructor
  · rintro ⟨A,t,h⟩
    exact ⟨A,t,fun _ _ _ _ _ _ f b p q hp hq h₁ h₂ hd hi =>
      (profitable_iff_reverse hq h₂ hi).mp (h _ _ f b p q hp hq h₁ h₂ hd hi)⟩
  rintro ⟨A,t,h⟩
  exact ⟨A,t,fun _ _ _ _ _ _ f b p q hp hq h₁ h₂ hd hi =>
    (profitable_iff_reverse hq h₂ hi).mpr (h _ _ f b p q hp hq h₁ h₂ hd hi)⟩

theorem claim_iff_reciprocal : Claim ↔ ReciprocalTest := by
  rw [claim_iff_entropy]
  constructor
  · rintro ⟨A,t,h⟩
    exact ⟨A,t,fun _ _ _ _ _ _ f b p q hp hq h₁ h₂ hd hi =>
      (profitable_iff_reciprocal hp hq h₁ h₂ hi).mp (h _ _ f b p q hp hq h₁ h₂ hd hi)⟩
  rintro ⟨A,t,h⟩
  exact ⟨A,t,fun _ _ _ _ _ _ f b p q hp hq h₁ h₂ hd hi =>
    (profitable_iff_reciprocal hp hq h₁ h₂ hi).mpr (h _ _ f b p q hp hq h₁ h₂ hd hi)⟩

end LogRank.Signal
