import IncidenceSumTorsion

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem sharp (hl : l.Nodup) (c : I → Bool) {a : ℕ} :
    (∀ x ∈ hit tick powerGroup c l ∅, a • x ∈ powerGroup l.toFinset) ↔
      (2:ℕ)^loss c l ∣ a := by
  constructor
  · intro h
    exact extracts hl (h _ (lower l c))
  · rintro ⟨k,rfl⟩ x hx
    rw [mul_comm,mul_smul]
    exact AddSubgroup.nsmul_mem _ (universal price l c hx) k

end IncidenceSum
