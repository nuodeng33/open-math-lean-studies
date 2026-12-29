module

public import LogRank.BoardReply

/-! Recovering the original table on every column admitting a usable word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}

def usable (x₀ : X) (g : Row s X → B → Bool) (e : Col s Y → B) (t : B → B) (y : Y) :=
  ∃ w : Word s, ∃ j : Fin s, w j ∉ difficult x₀ g (t (e (w,y))) j

def localBit (x₀ : X) (g : Row s X → B → Bool) (i : Msg x₀ g) (x : X) :=
  g (i.1.1,axis x₀ i.1.2 x) (representative (label x₀ g) i.2.1) ^^ i.2.2

def readRow (x₀ : X) (g : Row s X → B → Bool) (i : Msg x₀ g) (x : X) : Row s X :=
  (i.1.1,axis x₀ i.1.2 x)

theorem decode (he : Extends f g e) (x₀ : X) {y : Y} {t : B → B} (hy : usable x₀ g e t y) :
    ∃ (i : Msg x₀ g) (z : B), ∀ x,
      (Translates.change t g (readRow x₀ g i x) z ^^ localBit x₀ g i x) = f x y := by
  obtain ⟨w,j,hj⟩ := hy
  let z := e (w,y)
  obtain ⟨b,hb⟩ := predict x₀ (t z) j (w j) hj
  refine ⟨((j,w j),Set.rangeFactorization (label x₀ g) (t z),b),z,fun x => ?_⟩
  let u := (j,axis x₀ (w j) x)
  have hm : g u z = f x y := by
    rw [he u (w,y)]
    simp [u,board,axis]
  change ((g u z ^^ g u (t z)) ^^ (g u (prototype x₀ g (t z)) ^^ b)) = _
  rw [hm,← hb x]
  exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (c ^^ (b ^^ c))) = a by decide) _ _ _

theorem recover [Fintype B] (he : Extends f g e) (x₀ : X) (t : B → B)
    (hc : Computes (Translates.change t g) c)
    (hr : Nat.card (Set.range (label x₀ g)) ≤ 5^a)
    (p : Z → Y) (hp : ∀ z, usable x₀ g e t (p z)) :
    Computes (fun x z => f x (p z)) (bill s a c) :=
  reply _ hc (labels x₀ (a := a) (by rw [← Nat.card_eq_fintype_card];exact hr)) (readRow x₀ g) (localBit x₀ g) fun z => decode he x₀ (hp z)

end LogRank.Switchboard
