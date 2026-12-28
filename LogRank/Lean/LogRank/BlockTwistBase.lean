module

public import LogRank.BlockBounds

/-! Adjoining one AND bit to each side of the board relation.
Local output changes may depend on the entire input of the respective party. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}

abbrev TwistInput (n : ℕ) := Square n × Bool

def twist (B : Board n) (u v : TwistInput n → Bool) (x y : TwistInput n) : Bool :=
  ((relation B x.1 y.1 ^^ (x.2 && y.2)) ^^ u x) ^^ v y

private theorem bit_choice (a b d e c : Bool) :
    ((false ^^ a) ^^ d) = c ∨ ((false ^^ a) ^^ e) = c ∨
    ((false ^^ b) ^^ d) = c ∨ ((true ^^ b) ^^ e) = c := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases c <;> decide

theorem twist_on_diag (B : Board n) (hn : 0 < n) (u v : TwistInput n → Bool)
    (x : Square n) (c : Bool) : ∃ s t : Bool, twist B u v (x,s) (x,t) = c := by
  simp only [twist, relation_diag B hn, Bool.false_xor]
  rcases bit_choice (u (x,false)) (u (x,true)) (v (x,false)) (v (x,true)) c with h|h|h|h
  · exact ⟨false,false,h⟩
  · exact ⟨false,true,h⟩
  · exact ⟨true,false,h⟩
  exact ⟨true,true,h⟩

private theorem cancel_bits (a b d e : Bool)
    (h : (((a ^^ b) ^^ d) ^^ e) = (((false ^^ b) ^^ d) ^^ e)) : a = false := by
  cases b <;> cases d <;> cases e <;> cases a <;> first | rfl | contradiction

theorem twist_cross (B : Board n) (hn : 0 < n) (u v : TwistInput n → Bool)
    {x y : Square n} {s t : Bool} (hu : u (x,s) = u (y,s))
    (he : twist B u v (x,s) (y,t) = twist B u v (y,s) (y,t)) :
    relation B x y = false := by
  simp only [twist, relation_diag B hn, hu] at he
  exact cancel_bits _ _ _ _ he

theorem twist_independent (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) {I : Type} (a : I → Square n) (ha : Function.Injective a)
    (U : Finset I) {s t b c : Bool}
    (hu : ∀ x ∈ U, u (a x,s) = b)
    (he : ∀ x ∈ U, ∀ y ∈ U, twist B u v (a x,s) (a y,t) = c) :
    2^(m*m) * U.card ≤ Fintype.card (Square n) := by
  classical
  rw [← card_image_of_injective U ha]
  apply independent_card hn hm (rich_relation B)
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact twist_cross B (by omega) u v ((hu i hi).trans (hu j hj).symm)
    ((he i hi j hj).trans (he j hj j hj).symm)

end LogRank.BlockLift
