module

public import RankCompetition.NR01.GaleWords

/-!
Basic identities for binary fields and a carry bound.
A field is read after discarding all lower places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

theorem get_bit (h : k < w) (x j : ℕ) :
    (get w x j).testBit k = x.testBit (w*j+k) := by
  simp [get,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,h]

theorem get_and (w x y j : ℕ) :
    get w (x &&& y) j = (get w x j &&& get w y j) := by
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem get_or (w x y j : ℕ) :
    get w (x ||| y) j = (get w x j ||| get w y j) := by
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.or_div_two_pow,Nat.or_mod_two_pow]

theorem get_right (w x j k : ℕ) : get w (x >>> (w*k)) j = get w x (j+k) := by
  rw [add_comm j k]
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_add,pow_add]

theorem get_sum (h : ∀ i < t, get w x i + get w y i < 2^w) (hj : j < t) :
    get w (x+y) j = get w x j + get w y j := by
  induction j generalizing x y t with
  | zero =>
    have hx := h 0 hj
    simp only [get_zero] at hx ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt hx]
  | succ j ih =>
    have h₀ := h 0 (by omega)
    rw [get_zero,get_zero] at h₀
    have hd : (x+y)/2^w = x/2^w + y/2^w := by
      have he : x+y = x%2^w + y%2^w + 2^w*(x/2^w + y/2^w) := by
        rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      conv_lhs => rw [he]
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h₀,zero_add]
    rw [get_succ,get_succ w x,get_succ w y,hd]
    exact ih (t:=t-1) (fun i hi => by rw [← get_succ,← get_succ];exact h _ (by omega))
      (by omega)

theorem bit_bound (h : x < 2^w) (hi : w ≤ i) : x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi))]
  decide

theorem get_eq_zero (h : x < 2^(w*t)) (hj : t ≤ j) : get w x j = 0 := by
  rw [get,Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hj)))]
  simp

theorem bits_eq {x y : ℕ} (hx : x < 2^w) (hy : y < 2^w)
    (h : ∀ i < w, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact h i hi
  rw [bit_bound hx (by omega),bit_bound hy (by omega)]

theorem get_eq (hx : x < 2^(w*t)) (hy : y < 2^(w*t))
    (h : ∀ i < t, get w x i = get w y i) (hw : 0 < w) : x = y := by
  apply bits_eq hx hy
  intro i hi
  have hk : i/w < t := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
  have hm := Nat.mod_lt i hw
  simpa only [get_bit hm,Nat.div_add_mod] using congrArg (fun z : ℕ => z.testBit (i%w)) (h _ hk)

end Bits

end RankCompetition.NR01.Gale
