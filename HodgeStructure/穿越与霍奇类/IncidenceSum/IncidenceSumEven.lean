import IncidenceSumPrice

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

theorem witness (c : I → Bool) (l : List I) (s : Finset I) :
    (2:ℤ)^(marks c l + s.card) ∈ hit tick powerGroup c l s := by
  induction l generalizing s with
  | nil =>
    change (2:ℤ)^s.card ∣ (2:ℤ)^(0 + s.card)
    rw [zero_add]
  | cons i l ih =>
    cases he : c i with
    | false =>
      apply (screen he).mpr
      refine ⟨0, AddSubgroup.zero_mem _, _, ih s, ?_⟩
      simp [tick, marks, he]
    | true =>
      rw [consume he]
      have h := ih (insert i s)
      have hl : marks c l + (insert i s).card ≤ marks c (i::l) + s.card := by
        rw [marks, he]
        have hf := card_insert_le i s
        simp
        omega
      obtain ⟨a, ha⟩ := pow_dvd_pow (2:ℤ) hl
      rw [ha, mul_comm]
      simpa [zsmul_eq_mul] using AddSubgroup.zsmul_mem _ h a

end IncidenceSum
