module

public import LogRank.BoardReduction

/-! A common law of the endpoint suffices. The input-to-endpoint maps themselves can be arbitrary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}
variable {S : Finset I} {T : I → B → B}
variable [Fintype X] [Fintype Y] [Fintype B]

variable [Fintype I]

def Common (T : I → B → B) : Prop :=
  ∀ u v z, (univ.filter fun i => T i u = z).card = (univ.filter fun i => T i v = z).card

omit [Fintype Y] in
theorem Common.dominates (h : Common T) (e : Col s Y → B)
    (hd : 2*Fintype.card I ≤ 2^s * S.card) (y : Y) :
    Dominated S (endpoint T e y) := by
  let q : B := e (fun _ => 0,y)
  refine ⟨fun z => (univ.filter fun i => T i q = z).card,?_,?_⟩
  · rw [← card_eq_sum_card_fiberwise (f := fun i => T i q) (fun _ _ => mem_univ _),card_univ]
    exact hd
  intro w z
  apply le_trans _ (h (e (w,y)) q z).le
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)

theorem translations [AddGroup B] :
    Common (fun i x : B => i+x) := by
  intro u v z
  have h (t : B) : (univ.filter fun i => i+t = z) = {z-t} := by
    ext i
    simp [eq_sub_iff_add_eq]
  rw [h,h]
  simp

end LogRank.Switchboard
