module

public import RankCompetition.NR01.GaleWindow
public import RankCompetition.NR01.GaleOverflow

/-!
Read one bit per row to compare the exact number of available
positions with a prescribed minimum. The test counts 32 positions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

namespace Bits
variable {w t n k j i x y : ℕ} {f : ℕ → ℕ}

def enough (w x d : ℕ) :=
  gather (w*32) 32 ((rowSums w 32 x + rep (w*32) 32 * (64-d)) >>> 6)

theorem enough_iff (hw : 6 ≤ w) (hx : ∀ i, get w x i ≤ 1) (hj : j < 32)
    {d : ℕ} (hd : d ≤ 32) :
    (enough w x d).testBit j = true ↔ d ≤ ∑ k ∈ range 32, get w x (32*j+k) := by
  have hl : 2^7 ≤ (2:ℕ)^(w*32) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 64-d < 2^(w*32) := by omega
  have he (i : ℕ) (hi : i < 32) :
      get (w*32) (rowSums w 32 x) i + get (w*32) (rep (w*32) 32 * (64-d)) i < 2^7 := by
    rw [get_rep_mul hc hi, row_sums hw hx hi]
    have hs : (∑ k ∈ range 32, get w x (32*i+k)) ≤ 32 := by
      simpa using sum_le_sum (s:=range 32) (f:=fun k => get w x (32*i+k)) (g:=fun _ => 1)
        (fun _ _ => hx _)
    omega
  rw [enough, gather_true (by omega) hj (by omega),
    get_sum (fun i hi => (he i hi).trans_le hl) hj,
    upper_bit (show 0 < 7 by decide) (he _ hj),get_rep_mul hc hj,row_sums hw hx hj]
  omega

theorem clear_le (hw : 0 < w) (t x i : ℕ) : get w (clear w t x) i ≤ 1 := by
  rw [clear,get_and]
  refine Nat.and_le_right.trans ?_
  by_cases h : i < t
  · rw [get_rep hw h]
  rw [get_eq_zero (rep_lt hw) (le_of_not_gt h)]
  decide

theorem includes (hw : 6 ≤ w) (hx : ∀ i < 1024, get w x i < 2^(w-1)) (hj : j < 32)
    {t : Finset ℕ} (hl : ∀ k ∈ t, k < 32) (hz : ∀ k ∈ t, get w x (32*j+k) = 0) :
    (enough w (clear w 1024 x) t.card).testBit j = true := by
  have hs : t ⊆ range 32 := fun k hk => mem_range.mpr (hl k hk)
  have ht := card_le_card hs
  rw [card_range] at ht
  rw [enough_iff hw (clear_le (by omega) 1024 x) hj ht]
  let f (k : ℕ) := get w (clear w 1024 x) (32*j+k)
  calc
    _ = ∑ _ ∈ t, 1 := by simp
    _ = ∑ k ∈ t, f k := by
      refine sum_congr rfl fun k hk => ?_
      exact ((get_clear (by omega) hx (show 32*j+k < 1024 by have := hl k hk;omega)).mpr
        (hz k hk)).symm
    _ ≤ ∑ k ∈ range 32, f k := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

end Bits

end RankCompetition.NR01.Gale
