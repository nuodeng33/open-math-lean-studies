/-! The two-generator local computation for the surface group. -/
namespace PrymLie

variable {R : Type} [Lean.Grind.CommRing R]

theorem commutator_value (u v u' v' a b : R) (hu : u * u' = 1) (hv : v * v' = 1) :
    a + u * b + u * v * (-u' * a) + u * v * u' * (-v' * b)
      = (1-v)*a + (u-1)*b := by
  grind

theorem primitive_parameter (u v s t l : R)
    (hu : u - 1 = l * s) (hv : v - 1 = l * t) :
    (1-v)*s + (u-1)*t = 0 := by
  grind

theorem residual_summand (u v s t l a b : R)
    (hu : u - 1 = l * s) (hv : v - 1 = l * t) :
    (1-v)*a + (u-1)*b = l * (s*b - t*a) := by
  grind

theorem successive_parameter (u v s t l : R)
    (hu : u - 1 = l * s) (hv : v - 1 = l * t) :
    u*v-1 = l * (s+t+l*s*t) := by
  grind

attribute [local instance] Lean.Grind.Semiring.natCast
theorem parameter_power (l : R) (a : Nat) :
    ∃ k : R, (1 + l)^a - 1 = l * ((Nat.cast a : R) + l*k) := by
  induction a with
  | zero => exact ⟨0, by grind⟩
  | succ a ih =>
    obtain ⟨k, hk⟩ := ih
    have h := successive_parameter ((1+l)^a) (1+l) ((Nat.cast a : R) + l*k) 1 l hk (by grind)
    refine ⟨k+(Nat.cast a : R)+l*k, ?_⟩
    rw [Lean.Grind.Semiring.pow_succ]
    grind

end PrymLie
