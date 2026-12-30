module

public import LogRank.JointSelectBound

/-! A direct product bound for two simultaneous adaptive lists, using only the absence of a large monochromatic rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
variable {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

/-- No lower bound on the minority frequency inside a rectangle is needed.
Both lists may depend on both retained sets and on the player's entire word. -/
theorem escape (hf : Mixed f (2*m+6)) (hm : 64 ≤ m)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b ≤ n*m) (hk : k ≤ 2^(8*n))
    {U : Finset (W X s)} {V : Finset (W Y s)}
    (hu : Fintype.card (W X s) ≤ 2^b*U.card) (hv : Fintype.card (W Y s) ≤ 2^b*V.card)
    {A : W X s → Finset (W Bool s)} {B : W Y s → Finset (W Bool s)}
    (ha : ∀ x ∈ U, (A x).card ≤ k) (hd : ∀ y ∈ V, (B y).card ≤ k) :
    ∃ x ∈ U, ∃ y ∈ V, RelayGrid.addr f x y ∉ A x ∧ RelayGrid.addr f x y ∉ B y :=
  avoid (costs hf hm hb hu hv)
    (card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu)))
    (card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv)))
    hn hs hk ha hd

end LogRank.JointSelect
