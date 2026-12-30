module

public import LogRank.JointAddressPair

/-! The local obstruction survives real perturbations. Only the errors on the selected pair of fibers need be tested. -/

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

omit [Fintype X] [Fintype Y] in
theorem fiber {x : Fin s → X} {y : Fin s → Y}
    {a : Encoding R x b} {c : Encoding S y b}
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (ha : RelayRead.Good (a.mask P) (z (RelayGrid.addr f x y)))
    (hc : RelayRead.Good (c.mask Q) (z (RelayGrid.addr f x y)))
    {F : ↥R → ↥S → ℝ} (ht : 0 ≤ t) (hl : Lift F P Q t) (he : 0 ≤ ε)
    (hd : ∀ (i : ↥R) (j : ↥S), i.val.1 = x → j.val.1 = y →
      |Paths.signed (block (table f s d z) R S) i j - F i j| ≤ ε) :
    Real.sqrt (Fintype.card (Paths.Bits d):ℝ)*(3/4-ε) ≤ t := by
  let q := z (RelayGrid.addr f x y)
  obtain ⟨G,hG,hm⟩ := transport a c q hl
  apply RelayRead.robust (a.unit hp) (c.unit hq) ha hc ht hG he
  intro u v
  exact (hm u v).trans_le (hd (a.point u) (c.point v) rfl rfl)

theorem robust (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1)
    (hr : P.rank ≤ 2^k) (hr' : Q.rank ≤ 2^k)
    {F : ↥R → ↥S → ℝ} (ht : 0 ≤ t) (hl : Lift F P Q t) (he' : 0 ≤ ε)
    (hd : ∀ i j, |Paths.signed (block (table f s d z) R S) i j - F i j| ≤ ε) :
    Real.sqrt (Fintype.card (Paths.Bits d):ℝ)*(3/4-ε) ≤ t := by
  obtain ⟨x,y,a,c,ha,hc⟩ := pair hf hn hs hb hk hR hS hp hq hr hr' z
  exact fiber hp hq ha hc ht hl he' (fun i j _ _ => hd i j)

end LogRank.JointAddress
