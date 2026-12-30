module

public import LogRank.JointAddressBase

/-! Select the two base words together. Their common address avoids both lists after arbitrary restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open RelayCost
variable [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {R : Finset (Input X s d)} {S : Finset (Input Y s d)}
  {z : (Fin s → Bool) ≃ Fin (2^s)}
  [Fintype I] [Fintype J] {P : Matrix ↥R I ℝ} {Q : Matrix ↥S J ℝ}

theorem pair (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hr : P.rank ≤ 2^k) (hr' : Q.rank ≤ 2^k) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    ∃ (x : Fin s → X) (y : Fin s → Y)
      (a : Encoding R x (b+1)) (c : Encoding S y (b+1)),
      RelayRead.Good (a.mask P) (z (RelayGrid.addr f x y)) ∧
      RelayRead.Good (c.mask Q) (z (RelayGrid.addr f x y)) := by
  obtain ⟨x,hx,y,hy,hw,hv⟩ := hf hn hs hb hk (retain hR) (retain hS)
    (fun _ h => misses_bound hp hr z h)
    (fun _ h => misses_bound hq hr' z h)
  obtain ⟨a,ha⟩ := read_of_miss hx hw
  obtain ⟨c,hc⟩ := read_of_miss hy hv
  exact ⟨x,y,a,c,ha,hc⟩

end LogRank.JointAddress
