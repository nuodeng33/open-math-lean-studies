module

public import RankCompetition.NR01.GaleSpread

/-!
Every field is shorter than the carry position. After addition, a
marker records exactly whether the field was nonzero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

def bump (w t x : ℕ) := x + rep w t * (2^(w-1)-1)
def flags (w t x : ℕ) := gather w t (bump w t x >>> (w-1))
def clear (w t x : ℕ) := ((bump w t x >>> (w-1)) ^^^ rep w t) &&& rep w t

theorem upper_bit (hw : 0 < w) (hx : x < 2^w) :
    x.testBit (w-1) = true ↔ 2^(w-1) ≤ x := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have h : x / 2^(w-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ',Nat.sub_add_cancel hw]
    exact hx
  have he : 1 ≤ x / 2^(w-1) ↔ 2^(w-1) ≤ x := by
    rw [Nat.le_div_iff_mul_le (by positivity),one_mul]
  rw [Nat.mod_eq_of_lt h]
  omega

theorem bump_hit (hw : 0 < w)
    (hx : ∀ i < t, get w x i < 2^(w-1)) (hj : j < t) :
    (get w (bump w t x) j).testBit (w-1) = true ↔ get w x j ≠ 0 := by
  have hd : 2^w = 2^(w-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hw]
  have hh : 2^(w-1)-1 < 2^w := by
    have : 0 < 2^(w-1) := by positivity
    omega
  have hc (i : ℕ) (hi : i < t) : get w x i + get w (rep w t * (2^(w-1)-1)) i < 2^w := by
    rw [get_rep_mul hh hi]
    have := hx i hi
    omega
  rw [upper_bit hw (get_lt ..),bump,get_sum hc hj,get_rep_mul hh hj]
  have : 0 < 2^(w-1) := by positivity
  omega

theorem flag_hit (hw : t+2 ≤ w)
    (hx : ∀ i < t, get w x i < 2^(w-1)) (hj : j < t) :
    (flags w t x).testBit j = true ↔ get w x j ≠ 0 := by
  rw [flags,gather_true hw hj (by omega),bump_hit (by omega) hx hj]

theorem get_clear (hw : 0 < w) (hx : ∀ i < t, get w x i < 2^(w-1)) (hj : j < t) :
    get w (clear w t x) j = 1 ↔ get w x j = 0 := by
  have he := get_bit hw ((bump w t x >>> (w-1)) ^^^ rep w t) j
  have h₀ : (rep w t).testBit (w*j) = true := by
    simpa [get_rep hw hj] using (get_bit hw (rep w t) j).symm
  rw [Nat.testBit_xor,add_zero,Nat.testBit_shiftRight,add_comm (w-1),
    ← get_bit (show w-1 < w by omega),h₀] at he
  rw [Nat.testBit_zero] at he
  rw [clear,get_and,get_rep hw hj,Nat.and_one_is_mod]
  have h₁ := bump_hit hw hx hj
  simp only [Bool.xor_true, Bool.eq_not_iff] at he
  grind

end Bits

end RankCompetition.NR01.Gale
