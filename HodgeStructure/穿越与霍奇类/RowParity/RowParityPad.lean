import RowParityAppend

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} [Fintype ι]

def pad (f : ι → κ → B) (b : B) (e : ℕ) : ι ⊕ (Fin e × Bool) → κ → B :=
  Sum.elim f (fun _ _ => b)

theorem pad_pair (f : ι → κ → B) (b : B) (e : ℕ) (s : Finset κ) :
    Paired (pad f b e) univ s ↔ Paired f univ s := by
  apply append_pair
  refine ⟨fun r => (r.1,!r.2), fun r _ => ⟨mem_univ _,?_,?_,fun _ _ => rfl⟩⟩
  · simp
  · intro he
    exact Bool.not_ne_self _ (congrArg Prod.snd he)

theorem pad_count (ι : Type*) [Fintype ι] (e : ℕ) :
    Fintype.card (ι ⊕ (Fin e × Bool)) = Fintype.card ι + 2 * e := by
  simp [Fintype.card_prod,Nat.mul_comm]

end RowParity
