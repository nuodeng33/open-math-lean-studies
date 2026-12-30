import ColumnsWords

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

open scoped Classical

noncomputable def tally (cs : List (Col R)) (s : Finset R) : ℤ :=
  ∑ w : Word cs, if covered cs s w then (1:ℤ) else 0

theorem tally_nil (s : Finset R) : tally [] s = if s.card = 0 then 1 else 0 := by
  have he (w : Word ([] : List (Col R))) : covered [] s w ↔ s.card = 0 := by
    rw [card_eq_zero]
    constructor
    · intro h
      exact eq_empty_iff_forall_notMem.mpr (fun i hi => h i hi)
    · rintro rfl i hi
      exact False.elim (notMem_empty i hi)
  unfold tally
  change (∑ w : Unit, if covered [] s w then (1:ℤ) else 0) = _
  rw [Fintype.sum_unique]
  exact if_congr (he ()) rfl rfl

theorem tally_step (C : Col R) (s : Finset R) (cs : List (Col R)) :
    tally (C::cs) s = ∑ x, tally cs (rest C s x) := by
  unfold tally
  change (∑ w : Fin C.n × Word cs, if covered (C::cs) s w then (1:ℤ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp_rw [split_word]

theorem tally_count (cs : List (Col R)) (s : Finset R) : tally cs s = count cs s := by
  induction cs generalizing s with
  | nil => exact tally_nil s
  | cons c cs ih =>
    rw [tally_step,count]
    exact sum_congr rfl (fun _ _ => ih _)

end Columns
