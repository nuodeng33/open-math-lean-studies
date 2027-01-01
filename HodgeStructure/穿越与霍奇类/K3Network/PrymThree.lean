import PrymKernel

namespace KSPrym

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]
variable {U W : Submodule k V} {Q : V →ₗ[k] V →ₗ[k] k}
variable {α β : V →ₗ[k] k}

/-- The two inclusions and the scalar bracket, restricted to one colliding grade. -/
def Gate (Q : V →ₗ[k] V →ₗ[k] k) (U W : Submodule k V)
    (α β : V →ₗ[k] k) (c : k) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, α x • y - α y • x ∈ W) ∧
  (∀ x ∈ U, ∀ y ∈ U, Q x y = c * β (α x • y - α y • x))

theorem one_zero (per : ∀ z, (∀ v, Q z v = 0) → z = 0)
    (large : 5 ≤ Module.finrank k V)
    (both : ∀ z, ∃ x ∈ U, ∃ y ∈ W, x + y = z)
    {c d : k} (first : Gate Q U W α β c) (second : Gate Q W U β α d) :
    ∀ x ∈ U, α x = 0 := by
  intro u hu
  by_contra ne
  have full := extends_one u hu ne first.1 both
  have small := short_bound Q α β u per (W := W) (by
    intro x hx ha hb y hy
    rw [second.2 x hx y hy]
    simp [ha, hb]) full
  omega

theorem both_zero (per : ∀ z, (∀ v, Q z v = 0) → z = 0)
    (large : 5 ≤ Module.finrank k V)
    (both : ∀ z, ∃ x ∈ U, ∃ y ∈ W, x + y = z)
    {c d : k} (first : Gate Q U W α β c) (second : Gate Q W U β α d) :
    (∀ x ∈ U, α x = 0) ∧ (∀ y ∈ W, β y = 0) := by
  refine ⟨one_zero per large both first second,
    one_zero per large ?_ second first⟩
  intro z
  obtain ⟨x,hx,y,hy,rfl⟩ := both z
  exact ⟨y,hy,x,hx,add_comm _ _⟩

end KSPrym