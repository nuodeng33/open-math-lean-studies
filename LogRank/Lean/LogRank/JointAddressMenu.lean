module

public import LogRank.JointAddressMenuLower
public import LogRank.JointAddressMenuUpper

/-! Separation of a bounded menu from fully adaptive policies on the
same retained rectangle, with the same rank and squared-length caps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu RelayCost
open scoped Classical

variable {X Y : Type} {s d k j b n ℓ : ℕ} {t : ℝ}
    {f : X → Y → Bool} {z : (Fin s → Bool) ≃ Fin (2^s)}
    {R : Finset (Input X s d)} {S : Finset (Input Y s d)}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem menuGap (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (hd : d ≤ k) (ht : 1 ≤ t) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    3/4 - t/Real.sqrt (Fintype.card (Paths.Bits d):ℝ) ≤
      Gamma (fun a : Policy ↥R ↥S k => attainable t a) (targets f z R S) := by
  unfold Gamma
  rw [menuAdaptive hd ht,sub_zero]
  exact menuLower hf hn hs hb (by simpa using hk) hR hS le_rfl
    (zero_le_one.trans ht) z

theorem menuTradeoff (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(j*k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (hj : 1 ≤ j) (hd : d ≤ k) (ht : 1 ≤ t) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    menuCost f z R S k t (2^s) = 0 ∧
    W_inf (fun a : Policy ↥R ↥S k => attainable t a) (targets f z R S) = 0 ∧
    3/4 - t/Real.sqrt (Fintype.card (Paths.Bits d):ℝ) ≤
      Gamma (fun a : Policy ↥R ↥S k => attainable t a) (targets f z R S) ∧
    3/4 - t/Real.sqrt (Fintype.card (Paths.Bits d):ℝ) ≤ menuCost f z R S k t j := by
  have hm' : k ≤ j*k := Nat.le_mul_of_pos_left _ hj
  have hk' : 2^18*(k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n) :=
    (Nat.mul_le_mul_left _ (by omega :
      k+(b+1)+height (2^s*d+1)+1 ≤ j*k+(b+1)+height (2^s*d+1)+1)).trans hk
  exact ⟨menuUpper hd ht,menuAdaptive hd ht,menuGap hf hn hs hb hk' hR hS hd ht z,
    menuLower hf hn hs hb hk hR hS hj (zero_le_one.trans ht) z⟩

end LogRank.JointAddress
