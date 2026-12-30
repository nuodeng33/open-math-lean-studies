module

public import LogRank.JointAddressAmplify

/-! On every large retained rectangle, the same scale defeats exponentially many strategies and every single global response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open JointSelect StructureCompetition

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

theorem amplify_resists (hf : Mixed f (2*m+6)) (hm : 64 ≤ m)
    (hn : 8 ≤ n) (hl : m ≤ 2^n) (hb : b < n*m) (hk : k ≤ 2^(4*n)) :
    Resists (amplify f n) k b := by
  intro R S hR hS p F hF
  by_contra! hd
  have h₀ : 1 ≤ n := by omega
  have hs := robust (z := index (66*n)) (of_mixed hf hm) h₀ le_rfl
    hb (fit hn hb hl hk) hR hS p.unitP p.unitQ p.boundP p.boundQ
    (Nat.cast_nonneg k) hF (by norm_num : (0:ℝ) ≤ 1/2) hd
  rw [size_bits] at hs
  exact (price_gap h₀ hk).not_ge hs

/-- The masks are chosen on the retained sets. A policy may be selected
after both base words are known, with all response factors chosen last. -/
def Gap (f : X → Y → Bool) (n b : ℕ) :=
  ∀ (R : Finset (Side X n)) (S : Finset (Side Y n)),
    Fintype.card (Side X n) ≤ 2^b*R.card → Fintype.card (Side Y n) ≤ 2^b*S.card →
    let L := fun a : Policy ↥R ↥S (2^(2*n)) => attainable ((2:ℝ)^(2*n)) a
    let U := targets f (index (66*n)) R S
    W L U (2^(66*n)) = 0 ∧ W_inf L U = 0 ∧
      1/2 < Gamma L U ∧ 1/2 < W L U (2^(2*n))

theorem gap_of_avoids (hf : Avoids f ℓ) (hn : 8 ≤ n) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(2^(4*n)+(b+1)+height (2^(66*n)*(132*n)+1)+1) ≤ 2^(8*n)) :
    Gap f n b := by
  intro R S hR hS
  have hd : 132*n ≤ 2^(2*n) := by have := room hn; omega
  have hj : 1 ≤ (2:ℕ)^(2*n) := Nat.one_le_pow _ _ (by decide)
  have ht : 1 ≤ (2:ℝ)^(2*n) := one_le_pow₀ (by norm_num)
  rw [show (2:ℕ)^(4*n) = 2^(2*n)*2^(2*n) by rw [← pow_add]; congr 1; omega] at hk
  obtain ⟨h₁,h₂,h₃,h₄⟩ := menuTradeoff hf (by omega : 1 ≤ n) le_rfl hb hk hR hS hj hd ht
    (index (66*n))
  have h : 1/2 < 3/4 - (2:ℝ)^(2*n)/Real.sqrt (Fintype.card (Paths.Bits (132*n)):ℝ) := by
    rw [size_bits,lt_sub_comm,div_lt_iff₀ (by positivity),mul_comm ((3:ℝ)/4 - 1/2)]
    have hi := price_gap (by omega : 1 ≤ n)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*n ≤ 4*n by omega))
    simpa using hi
  exact ⟨h₁,h₂,h.trans_le h₃,h.trans_le h₄⟩

end LogRank.JointAddress
