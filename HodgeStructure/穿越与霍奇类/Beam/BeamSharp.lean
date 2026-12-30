import BeamBox
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    [FiniteDimensional k A] {d : ℕ}

theorem box_bound (m : Ideal A) (I : Ideal A) (d : ℕ) :
    d * need k m I ≤ need k m (block I d) := by
  have hi := inc k (multiple m I d)
  rw [box_size] at hi
  rw [need,need,box_size,Nat.mul_sub]
  omega

theorem box_zero {P Q : Ideal A} (h : ∀ x ∈ P, ∀ y ∈ Q, x*y=0) (d : ℕ) :
    vanish (block P d) (block Q d) :=
  fun _ hu _ hv => Finset.sum_eq_zero fun i _ => h _ (hu i) _ (hv i)

theorem exact_pair (m : Ideal A) (r d : ℕ) (hd : 0<d) : sides k m r ↔
    ∀ P Q : Submodule A (Fin d → A), vanish P Q → need k m P + need k m Q ≤ d*r := by
  constructor
  · exact fun h => vectors k m h
  · intro h P Q ho
    have h₁ := h _ _ (box_zero ho d)
    have h₂ := box_bound k m P d
    have h₃ := box_bound k m Q d
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_add]
    omega

end
end Sections
