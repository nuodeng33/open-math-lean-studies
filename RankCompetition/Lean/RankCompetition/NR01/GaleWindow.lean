module

public import RankCompetition.NR01.GaleSpread

/-!
A powers-of-two reduction computes all sliding window sums at
once. The entry bound holds on the entire word, so discarded high
positions cannot inject a carry into another row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

def total (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let y := total w x k
    y + (y >>> (w * 2^k))

theorem total_get (hx : ∀ i, get w x i ≤ 1) (hk : k < w) (j : ℕ) :
    get w (total w x k) j = ∑ l ∈ range (2^k), get w x (j+l) := by
  induction k generalizing j with
  | zero => simp [total]
  | succ k ih =>
    have hl : k < w := by omega
    have he (s) :
        get w (total w x k) s + get w (total w x k >>> (w*2^k)) s =
        ∑ l ∈ range (2^(k+1)), get w x (s+l) := by
      rw [get_right,ih hl,ih hl,pow_succ,mul_two,sum_range_add]
      simp only [Nat.add_assoc]
    rw [total,get_sum (t:=j+1) _ (by omega),he]
    intro i _
    rw [he]
    calc
      _ ≤ ∑ _l ∈ range (2^(k+1)), 1 := sum_le_sum fun _ _ => hx _
      _ = 2^(k+1) := by simp
      _ < 2^w := Nat.pow_lt_pow_right (by decide) hk

theorem total_le (hx : ∀ i, get w x i ≤ 1) (hk : k < w) (j : ℕ) :
    get w (total w x k) j ≤ 2^k := by
  rw [total_get hx hk]
  simpa using sum_le_sum (s:=range (2^k))
    (f:=fun l => get w x (j+l)) (g:=fun _ => 1) (fun _ _ => hx _)

def rowSums (w t x : ℕ) := total w x 5 &&& (rep (w*32) t * 63)

theorem row_sums (hw : 6 ≤ w) (hx : ∀ i, get w x i ≤ 1) (hj : j < t) :
    get (w*32) (rowSums w t x) j = ∑ l ∈ range 32, get w x (32*j+l) := by
  have hl : 6 ≤ w*32 := by omega
  have hh : 63 < (2:ℕ)^(w*32) :=
    lt_of_lt_of_le (by decide : 63 < (2:ℕ)^6) (Nat.pow_le_pow_right (by decide) hl)
  rw [rowSums,get_and,get_rep_mul hh hj,
    show 63 = (2:ℕ)^6-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have he := get_join (w:=w) (i:=j) (x:=total w x 5) (b:=32) (j:=0) (by decide)
  rw [get_zero,add_zero] at he
  rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hw), he, Nat.mod_eq_of_lt
    (show get w (total w x 5) (32*j) < 2^6 by
      have := total_le hx (show 5 < w by omega) (32*j)
      omega)]
  exact total_get hx (by omega) _

end Bits

end RankCompetition.NR01.Gale
