import EllipticGateTriangular

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)
variable [CharZero K]
variable (A : Submodule K H) (ident : ∀ i, full s i = A)
include ident

theorem two {i j : I} (hij : i ≠ j) : reading s i ⊓ reading s j = A := by
  refine le_antisymm ?_ (le_inf (inside s A ident i) (inside s A ident j))
  intro x hx
  exact erase_one s A ident i hx.1 (foreign s hij.symm hx.2)

theorem one (i : I) {S : Set H} (hS : ∀ x ∈ S, s.L i x = 0) :
    S ∩ (reading s i : Set H) = S ∩ (A : Set H) := by
  ext x
  exact ⟨fun hx => ⟨hx.1,erase_one s A ident i hx.2 (hS x hx.1)⟩,
    fun hx => ⟨hx.1,inside s A ident i hx.2⟩⟩

theorem matrix_test {i j : I} (hij : i ≠ j) (x : H) :
    (∃ y, (x,y) ∈ s.lo i) ∧ (∃ y, (x,y) ∈ s.lo j) ↔ x ∈ A := by
  rw [← seen,← seen,← two s A ident hij]
  exact Iff.rfl

end EllipticGate
