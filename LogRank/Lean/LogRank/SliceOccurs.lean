module

public import LogRank.SliceException

/-! The change on a fixed word contains a large subtable of the original problem up to a column flip. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slice

open Finset Matrix Module Switchboard Axis Fibre LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}

variable [Fintype X] [Fintype Y] {H : B → Fin s → Finset (Fin q)}
  {N : A → B → Bool} {t : B → B}

def Occurs (f : X → Y → Bool) (N : A → B → Bool) : Prop :=
  ∃ (U : Finset X) (V : Finset Y), 7*Fintype.card X ≤ 8*U.card ∧
    7*Fintype.card Y ≤ 8*V.card ∧
    ∃ (l : U → A) (b : V → B) (c : Y → Bool),
      ∀ x y, N (l x) (b y) = (f x.val y.val ^^ c y.val)

theorem Occurs.back {M : Z → B → Bool} {u : A → Z}
    (ho : Occurs f (fun x => M (u x))) : Occurs f M := by
  obtain ⟨U,V,hu,hv,l,b,c,h⟩ := ho
  exact ⟨U,V,hu,hv,u ∘ l,b,c,h⟩

theorem occur [Nonempty X] [Nonempty Y] (he : Includes f g e) (hp : ¬ Poor H e t)
    (hv : ∀ j, Visible (fun p z => g (j,p) z) (fun z => H z j)) :
    Occurs f (Translates.change t g) := by
  unfold Poor at hp
  push Not at hp
  obtain ⟨w,j,hu⟩ := hp
  let V := clients H e t w j
  obtain ⟨y,hy⟩ := card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos (by decide) Fintype.card_pos) hu))
  obtain ⟨U,hs,p,hi,hh⟩ := hv j (w j) ⟨t (e (w,y)),(mem_filter.mp hy).2⟩
  have hx : U.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos (by decide) Fintype.card_pos) hs))
  let x₀ : U := ⟨hx.choose,hx.choose_spec⟩
  let a z := t (e (w,z))
  refine ⟨U,V,hs,hu,fun x => (j,p x),fun y => e (w,y.val),fun y => g (j,p x₀) (a y),?_⟩
  intro x v
  have ht : g (j,p x) (e (w,v.val)) = f x.val v.val := by
    rw [he]
    exact congrArg (fun z => f z v.val) (hi _)
  have hf : g (j,p x) (a v.val) = g (j,p x₀) (a v.val) :=
    hh _ (mem_filter.mp v.property).2 x x₀
  exact congrArg₂ (· ^^ ·) ht hf

end LogRank.Slice
