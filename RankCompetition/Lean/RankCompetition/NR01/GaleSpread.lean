module

public import RankCompetition.NR01.GaleGather

/-!
Expand a dense bit vector to equally spaced markers, repeat a
row in disjoint fields, and verify a single marker location.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

def spread (w t x : ℕ) := rep (w-1) t * x &&& rep w t

theorem spread_lt (hw : 0 < w) (t x : ℕ) : spread w t x < 2^(w*t) :=
  Nat.and_le_right.trans_lt (rep_lt hw)

theorem get_spread (hw : t+1 ≤ w) (hx : x < 2^(w-1)) (hj : j < t) :
    get w (spread w t x) j = get 1 x j := by
  have he := get_rep_mul hx hj
  have h := get_bit (show j < w-1 by omega) (rep (w-1) t * x) j
  rw [show (w-1)*j+j=w*j by rw [← Nat.succ_mul,show (w-1).succ = w by omega],he] at h
  rw [spread,get_and,get_rep (by omega) hj,Nat.and_one_is_mod,get_one _ _ _ (by omega)]
  apply bits_eq (get_lt _ _ _) (get_lt _ _ _)
  intro i hi
  have : i=0 := by omega
  subst i
  rw [get_bit (by decide : 0 < 1),get_bit (by decide : 0 < 1),add_zero,add_zero,one_mul,one_mul]
  exact h.symm

theorem get_join {b : ℕ} (x : ℕ) (hj : j < b) :
    get w (get (w*b) x i) j = get w x (b*i+j) := by
  have hm : 2^(w*j)*2^w ∣ 2^(w*b) := by
    rw [← pow_add,← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left w hj)
  simp only [get,Nat.shiftRight_eq_div_pow,Nat.left_distrib w (b*i) j,← Nat.mul_assoc,
    pow_add,← Nat.div_div_eq_div_mul]
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hm, Nat.mod_mul_right_div_self]

theorem get_row {b : ℕ} (hx : x < 2^(w*b)) (hi : i < t) (hj : j < b) :
    get w (rep (w*b) t * x) (b*i+j) = get w x j := by
  rw [← get_join _ hj,get_rep_mul hx hi]

theorem gather_true (hw : t+2 ≤ w) (hj : j < t) {l : ℕ} (hl : l < w) :
    (gather w t (x >>> l)).testBit j = (get w x j).testBit l := by
  rw [gather_bit hw hj,Nat.testBit_shiftRight,get_bit hl,add_comm l]

theorem get01 (hw : 0 < w) (hj : j < t) :
    get w ((x >>> i) &&& rep w t) j ≤ 1 := by
  rw [get_and,get_rep hw hj]
  exact Nat.and_le_right

theorem read_marker (hw : 0 < w) (hj : j < t) (hi : i < w) :
    get w ((x >>> i) &&& rep w t) j = 1 ↔ (get w x j).testBit i := by
  have he := get_bit (show 0 < w from hw) (x >>> i) j
  rw [Nat.testBit_shiftRight,add_zero,add_comm i,← get_bit hi] at he
  rw [get_and,get_rep hw hj,Nat.and_one_is_mod,← he,Nat.testBit_zero]
  simp

end Bits

end RankCompetition.NR01.Gale
