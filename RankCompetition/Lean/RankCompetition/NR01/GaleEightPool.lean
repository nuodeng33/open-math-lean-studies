module

public import RankCompetition.NR01.GaleEightPath

/-! A disjoint field is live if its support is neither contained in the
current edge nor ruled out by completing an alternating subsequence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

namespace Path

open Bits

variable {e : Table} {s : Node} {i j k x : ℕ}

theorem conflict_get (e : Table) (s : Node) (j : ℕ) (hk : k < 32) :
    get 160 (conflict e s j) k =
      ((s.twice &&& (e s.last j).first % 2^127) &&& (e k k).second % 2^127) := by
  have h (i : ℕ) (_ : i < 32) : (e i i).second % 2^127 < 2^160 :=
    (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^127)).trans_le (by decide)
  have hf : s.twice &&& (e s.last j).first % 2^127 < 2^160 :=
    Nat.and_le_right.trans_lt ((Nat.mod_lt _ (by decide : 0 < (2:ℕ)^127)).trans_le (by decide))
  rw [conflict,get_and,get_rep_mul hf hk,columns,get_vec h hk]

theorem conflict_lt (e : Table) (s : Node) (j : ℕ) :
    ∀ k < 32, get 160 (conflict e s j) k < 2^(160-1) := by
  intro k hk
  rw [conflict_get e s j hk]
  exact Nat.and_le_right.trans_lt ((Nat.mod_lt _ (by decide : 0 < (2:ℕ)^127)).trans_le
    (by decide))

theorem conflict_free (hk : k < 32) (hr : Retain e s j k) :
    get 160 (conflict e s j) k = 0 := by
  rw [conflict_get e s j hk]
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases h : r < 127
  · simp only [Nat.testBit_and,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,
      Nat.zero_testBit,Bool.eq_false_iff,Ne,Bool.and_eq_true]
    exact fun hc => hr.2.2 r h hc.1.1 hc.1.2 hc.2
  simp only [Nat.testBit_and,Nat.testBit_mod_two_pow,decide_eq_false h,
    Bool.false_and,Bool.and_false,Nat.zero_testBit]

theorem kept_field (hk : k < 32) (hr : Retain e s j k) :
    get 160 (remaining e s j) k = 1 := by
  have hx (x : ℕ) : x % 2^32 < 2^(160-1) :=
    (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^32)).trans_le (by decide)
  rw [remaining,get_and,get_spread (by decide) (hx _) hk,
    (get_clear (by decide) (conflict_lt e s j) hk).mpr (conflict_free hk hr)]
  have hw : (s.live &&& ((e s.last j).contained ^^^ (2^32-1))).testBit k = true := by
    have hc : (e s.last j).contained.testBit k = false := Bool.eq_false_iff.mpr hr.2.1
    rw [Nat.testBit_and,hr.1,Nat.testBit_xor,hc,Nat.testBit_two_pow_sub_one,decide_eq_true hk]
    rfl
  rw [beq_iff_eq.mp ((one_bit _ _).trans (by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,hw]))]
  rfl

theorem kept_index (hk : k < 32) (hr : Retain e s j k) :
    (onward e s j).live.testBit k := by
  change (gather 160 32 (remaining e s j)).testBit k = true
  rw [gather_bit (by decide) hk,← add_zero (160*k),← get_bit (show 0 < 160 by decide),
    kept_field hk hr]
  decide

theorem field_sum (n : ℕ) (f : ℕ → ℕ) :
    vec 160 n f ≡ ∑ i ∈ range n, f i [MOD 2^160-1] := by
  induction n generalizing f with
  | zero => simp [vec,Nat.ModEq]
  | succ n ih =>
    have h : (2:ℕ)^160 ≡ 1 [MOD 2^160-1] := by decide
    rw [step,sum_range_succ']
    have ht := (h.mul (ih (fun i => f (i+1)))).add_left (f 0)
    rw [one_mul,add_comm (f 0) (∑ i ∈ range n, f (i + 1))] at ht
    exact ht

theorem remaining_sum (e : Table) (s : Node) (j : ℕ) :
    remaining e s j % (2^160-1) = ∑ k ∈ range 32, get 160 (remaining e s j) k := by
  have hl (i : ℕ) (_ : i < 32) : get 160 (remaining e s j) i ≤ 1 := by
    rw [remaining,get_and]
    exact Nat.and_le_right.trans (clear_le (by decide) ..)
  have hx : remaining e s j < 2^(160*32) :=
    Nat.and_le_left.trans_lt (spread_lt (by decide) ..)
  have hf (i : ℕ) (_ : i < 32) := get_lt 160 (remaining e s j) i
  have he := get_eq hx (vec_lt hf) (fun i hi => (get_vec hf hi).symm) (by decide)
  have h := field_sum 32 (get 160 (remaining e s j))
  rw [← he] at h
  apply Eq.trans h
  apply Nat.mod_eq_of_lt
  have ht := sum_le_sum (s:=range 32) (fun i hi => hl i (mem_range.mp hi))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at ht
  exact ht.trans_lt (by decide)

theorem enough_remaining {U : Finset ℕ} (hl : ∀ k ∈ U, k < 32)
    (hr : ∀ k ∈ U, Retain e s j k) :
    U.card ≤ remaining e s j % (2^160-1) := by
  rw [remaining_sum]
  calc
    _ = ∑ _ ∈ U, 1 := by simp
    _ = ∑ k ∈ U, get 160 (remaining e s j) k := by
      exact sum_congr rfl fun k hk => (kept_field (hl k hk) (hr k hk)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (hl k hk))
      (fun _ _ _ => Nat.zero_le _)

end Path

end RankCompetition.NR01.Gale.Small
