module

public import LogRank.JointSelectEscape
public import LogRank.JointAddressList
public import LogRank.RelayCostTable

/-! Both the moment argument and purely combinatorial mixing suffice for joint addressing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

/-- Any obstruction to a short pair of address lists can supply the
base table. The two lemmas below give separate ways of verifying it. -/
def Avoids (f : X → Y → Bool) (ℓ : ℕ) :=
  ∀ {n s b k : ℕ}, 1 ≤ n → 66*n ≤ s → b ≤ n*ℓ → k ≤ 2^(8*n) →
    ∀ {U : Finset (Fin s → X)} {V : Finset (Fin s → Y)},
    Fintype.card (Fin s → X) ≤ 2^b*U.card → Fintype.card (Fin s → Y) ≤ 2^b*V.card →
    ∀ {A : (Fin s → X) → Finset (Fin s → Bool)}
      {B : (Fin s → Y) → Finset (Fin s → Bool)},
    (∀ x ∈ U, (A x).card ≤ k) → (∀ y ∈ V, (B y).card ≤ k) →
    ∃ x ∈ U, ∃ y ∈ V, RelayGrid.addr f x y ∉ A x ∧ RelayGrid.addr f x y ∉ B y

theorem of_moment (hT : 4 ≤ ℓ) (he : Even ℓ)
    (hm : (2:ℝ)^(ℓ*ℓ) * ParityGrid.moment f ℓ ≤ 2^ℓ) : Avoids f ℓ := by
  intro n s b k hn hs hb hk U V hU hV A B hA hB
  exact RelayGrid.avoid_of_price hT he hm hb (RelayGrid.address_price hn hs hk)
    hU hV hA hB

theorem of_mixed (hf : JointSelect.Mixed f (2*ℓ+6)) (hm : 64 ≤ ℓ) : Avoids f ℓ := by
  intro n s b k hn hs hb hk U V hU hV A B hA hB
  exact JointSelect.escape hf hm hn hs hb hk hU hV hA hB

end LogRank.JointAddress
