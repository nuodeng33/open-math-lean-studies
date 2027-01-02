import IncidenceSumGroup

namespace IncidenceSum

open Finset
open scoped Classical

variable {I M : Type*} [AddCommGroup M]
variable {L : I → M →+ M} {B : Finset I → AddSubgroup M} {c : I → Bool}
variable {i : I} {l : List I} {s : Finset I} {x : M}

def powerGroup (s : Finset I) : AddSubgroup ℤ where
  carrier := {t | (2:ℤ)^s.card ∣ t}
  add_mem' := fun a b => dvd_add a b
  zero_mem' := dvd_zero _
  neg_mem' := fun a => dvd_neg.mpr a

def tick (_ : I) : ℤ →+ ℤ := AddMonoidHom.id ℤ

theorem price : Price (tick (I:=I)) powerGroup := by
  intro i s x hx
  change (2:ℤ)^s.card ∣ x at hx
  change (2:ℤ)^(insert i s).card ∣ (2:ℕ) • x
  have hp := pow_dvd_pow (2:ℤ) (card_insert_le i s)
  rw [pow_succ'] at hp
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  exact hp.trans (mul_dvd_mul_left 2 hx)

def marks (c : I → Bool) : List I → ℕ
  | [] => 0
  | i :: is => if c i then marks c is + 1 else marks c is

theorem marks_loss (c : I → Bool) (l : List I) :
    marks c l + loss c l = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [marks, loss, List.length_cons]
    split <;> omega

end IncidenceSum
