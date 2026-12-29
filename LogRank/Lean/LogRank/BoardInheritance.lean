module

public import LogRank.BoardPanels

/-! For each successful map, all low-rank rectangle covers inherit the two-color lower bound of a single resistant table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}

open BlockLift StructureCompetition

variable {m p : ℕ} [Fintype X] [Fintype B] {f : X → X → Bool}
  {g : Row s X → B → Bool} {e : Col s X → B} {t : B → B} {v : Bool}

omit [Fintype X] in
theorem label_size (x₀ : X)
    (hr : Nat.card (Set.range (label x₀ g)) ≤ 5^a) :
    Nat.card (Msg x₀ g) ≤ 2^labelBits s a := by
  rw [Nat.card_eq_fintype_card] at hr ⊢
  exact labels x₀ hr

theorem inherited (hf : StableFamily m p f) (he : Extends f g e) (x₀ : X)
    (hu : ∀ y, usable x₀ g e t y)
    (hr : (bitMatrix g).rank ≤ (bitMatrix (board s f)).rank + a)
    (hs : labelBits s a ≤ p) (hk : k ≤ 2^p)
    (hp : Panels.Family (Translates.change t g) v d k) :
    2^(m*m/2) ≤ 2^p * d := by
  choose u q h using fun y => decode he x₀ (hu y)
  let G := fun x y => localBit x₀ g (u y) x
  have hm : Fintype.card (Msg x₀ g) ≤ 2^p := by
    have hl := he.count x₀ hr
    rw [← Nat.card_eq_fintype_card] at hl ⊢
    exact (label_size (g := g) (a := a) x₀ hl).trans (Nat.pow_le_pow_right (by decide) hs)
  have hc : (commMatrix G).rank ≤ 2^p := (mask_price (localBit x₀ g) u).trans hm
  have hh : Panels.Family (changeBy f G) v (Fintype.card (Msg x₀ g) * d) k := by
    apply routed hp (readRow x₀ g) q u
    intro x y
    unfold changeBy G
    rw [← h y x]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ b) = a by decide) _ _
  exact ((hf.changed G hc).panels v _ k hk hh).trans (Nat.mul_le_mul_right _ hm)

theorem inherited_cover (hf : StableFamily m p f) (he : Extends f g e) (x₀ : X)
    (hu : ∀ y, usable x₀ g e t y)
    (hr : (bitMatrix g).rank ≤ (bitMatrix (board s f)).rank + a)
    (hs : labelBits s a ≤ p) (hc : Covers (Translates.change t g) v d) :
    2^(m*m/2) ≤ 2^p * d :=
  inherited hf he x₀ hu hr hs
    ((show v.toNat ≤ 1 by cases v <;> decide).trans (Nat.two_pow_pos p)) (Panels.of_cover hc)

end LogRank.Switchboard
