module

public import LogRank.MotionCosets

/-! The set of selectable shifts need not be closed under addition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

variable {g : X → Y → Bool} {ρ : G → Y → Y}

open LogRankConjecture
variable [Fintype X] [Fintype Y]

def priceOn (l b c : ℕ) := 2*b+(c+privateBits l (sumCost b c))

theorem private_set [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ) (ha : Acts ρ)
    (hd : Fintype.card G ≤ 2^b * S.card) (hc : ∀ t ∈ S, Cheap g ρ c t)
    (hr : (bitMatrix g).rank ≤ r) :
    Computes (useShift g ρ S) (priceOn (height r) b c) := by
  obtain ⟨H,hi,h⟩ := cheap_subgroup hG hχ ha hd hc
  have hh := private_action (binary_in hG H) (hχ.restrict H) (ha.drift H)
    (fun t => h t.val t.property) hr
  have hs := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hd)
  exact request ha hi hh hc (card_pos.mp hs)

theorem selected [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ) (ha : Acts ρ)
    (hd : Fintype.card G ≤ 2^b * S.card) (hc : ∀ t ∈ S, Cheap g ρ c t)
    (hr : (bitMatrix g).rank ≤ r) (y : Z → Y) (a : Z → G) (hs : ∀ z, a z ∈ S) :
    Computes (bitChange g y (fun z => ρ (a z) (y z))) (priceOn (height r) b c) :=
  (private_set hG hχ ha hd hc hr).pullInputs id (fun z => (y z,⟨a z,hs z⟩))

theorem private_observed [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ) (ha : Acts ρ)
    (hd : Fintype.card G ≤ 2^b * S.card)
    (hc : ∀ t ∈ S, Seen (Translates.change (ρ t) g) c)
    (hr : (bitMatrix g).rank ≤ r) :
    Computes (useShift g ρ S) (priceOn (height r) b (menuCost (height r) c)) := by
  refine private_set hG hχ ha hd (fun t ht => ?_) hr
  obtain ⟨_,h⟩ := (seen_iff _ _).mp (hc t ht)
  exact from_one hr h

theorem lower [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : Acts ρ) (hd : Fintype.card G ≤ 2^b * S.card)
    (hc : priceOn (height (commMatrix g).rank) b c < detCommComplexity (useShift g ρ S)) :
    ∃ t ∈ S, c < detCommComplexity (Translates.change (ρ t) g) := by
  by_contra! hn
  have ht := private_set hG hχ ha hd (c := c)
    (fun t h => (computes_min _).weaken (hn t h)) (r := (bitMatrix g).rank) le_rfl
  exact hc.not_ge ht.cost_le

end LogRank.Motion
