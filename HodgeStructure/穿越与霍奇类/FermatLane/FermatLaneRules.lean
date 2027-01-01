import FermatLaneSetup

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

structure Laws (v : ℕ → A) : Prop where
  zero : v 0 = 0
  half : v 55 = 0
  reflect : ∀ j : ℕ, 1 ≤ j → j < 55 → pair v j = 0
  fibre : ∀ p a : ℕ, (p = 2 ∨ p = 5 ∨ p = 11) → 1 ≤ a → a < 110/p → dist v p a = 0

def alpha (v : ℕ → A) : A := v 1 + v 31 + v 81 + v 91 + v 71 + v 55

theorem dist_map (f : Word →ₗ[ℤ] A) (p j : ℕ) :
    f (dist unit p j) = dist (fun i => f (unit i)) p j := by
  simp [dist, map_list_sum, Function.comp_def]

theorem base_eq (f : Word →ₗ[ℤ] A) :
    base ≤ LinearMap.ker f ↔ Laws (fun j => f (unit j)) := by
  rw [base, Submodule.span_le]
  constructor
  · intro h
    refine ⟨h Rule.origin, h Rule.half, ?_, ?_⟩
    · intro j hj hl
      have hh : f (pair unit j) = 0 := h (Rule.reflect _ hj hl)
      simpa only [pair, map_add] using hh
    · intro p j hp ha hb
      rw [← dist_map]
      exact h (Rule.fibre p j hp ha hb)
  · intro h x hx
    change Rule x at hx
    change f x = 0
    cases hx with
    | origin => exact h.zero
    | half => exact h.half
    | reflect j h1 h2 =>
      rw [pair, map_add]
      exact h.reflect _ h1 h2
    | fibre p j hp ha hb =>
      rw [dist_map]
      exact h.fibre p j hp ha hb

theorem seed_eval (f : Word →ₗ[ℤ] A) :
    f seed = alpha (fun j => f (unit j)) := by simp [seed, alpha]

end FermatLane
