import IncidenceSumReturn

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem extracts (hl : l.Nodup) {a : ℕ}
    (h : a • ((2:ℤ)^(marks c l)) ∈ powerGroup l.toFinset) :
    (2:ℕ)^(loss c l) ∣ a := by
  change (2:ℤ)^l.toFinset.card ∣ a • ((2:ℤ)^(marks c l)) at h
  rw [List.toFinset_card_of_nodup hl, ← marks_loss c l, pow_add, nsmul_eq_mul, mul_comm (a : ℤ)] at h
  have e := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^marks c l ≠ 0)).mp h
  exact_mod_cast e

end IncidenceSum
