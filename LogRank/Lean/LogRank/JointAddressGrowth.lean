module

public import LogRank.JointAddressCommunication

/-! On the same sequence the mask budget dominates every fixed power of the rank bit length. Its rectangle loss exceeds all powers below log₂ 3. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable {p v a : ℕ}

theorem eventually_power (hp : 2^p < v) (a : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ h ≥ m, a * height (ranks (h^2) h)^p ≤ v^h := by
  obtain ⟨m,hm,h₀⟩ := FourTree.beats_polynomial (by positivity) hp (a*3000^p) (3*p)
  refine ⟨m,hm,fun h hh => ?_⟩
  have hj := hm.trans_le hh
  have he := (lengths (Nat.one_le_pow 2 h hj) hj).2
  apply (Nat.mul_le_mul_left a (Nat.pow_le_pow_left he p)).trans
  apply le_trans _ (h₀ h hh)
  rw [show 3000*h^2*h*2^h = 3000*h^3*2^h by ring,
    mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm h p]
  exact le_of_eq (by ring)

theorem eventually_loss (hp : 2^p < 3^v) (a : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ h ≥ m,
      a * height (ranks (h^2) h)^p < loss (h^2) h ^ v := by
  obtain ⟨m,hm,h₀⟩ := eventually_power hp (a+1)
  refine ⟨m,hm,fun h hh => ?_⟩
  have hj := hm.trans_le hh
  have hl : 3^h ≤ loss (h^2) h := (Nat.le_mul_of_pos_left _ (by positivity :
    0 < h^2*h)).trans (loss_floor (Nat.one_le_pow 2 h hj) h)
  have ht := h₀ h hh
  rw [← pow_mul,mul_comm v h,pow_mul] at ht
  apply lt_of_lt_of_le _ (ht.trans (Nat.pow_le_pow_left hl v))
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by have := height_pos (ranks (h^2) h); positivity)

theorem eventually_masks (a p : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ h ≥ m,
      a * height (ranks (h^2) h)^p ≤ 2^(4*h^2) := by
  obtain ⟨m,_,h₀⟩ := eventually_power
    (show 2^p < 2^(p+1) from Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) a
  refine ⟨m+p+1,by omega,fun h hh => ?_⟩
  apply (h₀ h (by omega)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end LogRank.JointAddress
