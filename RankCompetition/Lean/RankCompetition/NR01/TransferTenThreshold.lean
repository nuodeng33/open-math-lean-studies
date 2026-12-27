module

public import RankCompetition.NR01.TransferTenOps
public import RankCompetition.NR01.TransferTenFastOutput

/-! Threshold tests use the chosen digit after a constant
is added to every field. The address is unrestricted
within the layer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

variable {a i j k : ℕ} {x : Layer}

lemma bit_at (ha : a < 2^j + 2^j) :
    a.testBit j = true ↔ 2^j ≤ a := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  rcases lt_or_ge a (2^j) with h|h
  · rw [Nat.div_eq_of_lt h]
    exact iff_of_false (by decide) h.not_ge
  have he : a / 2^j = 1 := by
    rw [Nat.div_eq_of_lt_le (by simpa using h : 1*(2:ℕ)^j ≤ a) (by
      rw [show (1+1)*(2:ℕ)^j = 2^j + 2^j by ring]
      exact ha)]
  rw [he]
  exact iff_of_true (by decide) h

lemma rise_iff (hi : i < x.size) (hj : j < 32) (hk : k ≤ 2^j)
    (ha : ∀ r < x.size, get 32 a r < 2^j) :
    onBit (rise x a j k) i ↔ k ≤ get 32 a i := by
  have hl : 2^j < (2:ℕ)^32 := Nat.pow_lt_pow_right (by decide) hj
  have hu : 2^j + 2^j ≤ (2:ℕ)^32 := by
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hj
  have hd : 2^j-k < (2:ℕ)^32 := by omega
  have he (r) (hr : r < x.size) :
      get 32 a r + get 32 ((2^j-k)*full x) r < 2^32 := by
    rw [get_constant hr hd]
    have := ha r hr
    omega
  rw [rise,on_and,and_iff_left (show onBit (full x) i from bank_iff.mpr hi),
    onBit,Nat.testBit_shiftRight,Nat.add_comm j,← get_bit hj,get_sum he hi,
    get_constant hi hd]
  have := ha i hi
  rw [bit_at (by omega)]
  omega

lemma exactly_iff (hi : i < x.size) (hj : j < 32) (hk : k < 2^j)
    (ha : ∀ r < x.size, get 32 a r < 2^j) :
    onBit (exactly x a j k) i ↔ get 32 a i = k := by
  rw [exactly,on_and,on_neg hi,rise_iff hi hj hk.le ha,rise_iff hi hj hk ha]
  omega

lemma few_iff (hi : i < x.size) (hk : k ≤ 8)
    (ha : ∀ r < x.size, get 32 a r < 8) :
    onBit (few x a k) i ↔ get 32 a i < k := by
  rw [few,on_neg hi]
  change ¬ onBit (rise x a 3 k) i ↔ _
  rw [rise_iff hi (by decide : 3 < 32) hk ha]
  exact not_le

lemma equalCount_iff (hi : i < x.size) (hk : k < 16)
    (ha : ∀ r < x.size, get 32 a r < 16) :
    onBit (equalCount x a k) i ↔ get 32 a i = k := by
  have he : equalCount x a k = exactly x a 4 k := by
    unfold equalCount exactly rise
    rw [show 15-k = 2^4-(k+1) by omega]
  rw [he]
  exact exactly_iff hi (by decide) hk ha
end RankCompetition.NR01.Odd.Ten.Fast
