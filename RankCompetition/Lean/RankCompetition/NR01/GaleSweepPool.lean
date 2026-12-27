module

public import RankCompetition.NR01.GaleSweepRoute

/-!
The live indices are stored as marker bits. Counting these bits gives a lower bound whenever a suffix of a simple route survives.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}

def Present (x j : ℕ) : Prop := x.testBit (196*j) = true

def marker (j : ℕ) := 1 <<< (196*j)
def all := rep 196 32

def remove (x j : ℕ) := x &&& (all ^^^ marker j)

def amount (x : ℕ) := total 196 (x &&& all) 5 % 64

variable {x y : ℕ}

theorem all_yes (hj : j < 32) : Present all j := by
  have he := get_bit (show 0 < 196 by decide) all j
  rw [add_zero,all,get_rep (by decide) hj] at he
  exact he.symm.trans (by decide)

theorem live_remove (hj : j < 32) (h : Present x j) (he : j ≠ i) :
    Present (remove x i) j := by
  have hh := all_yes hj
  have hs : (marker i).testBit (196*j) = false := by
    rw [marker,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp [Ne.symm he]
  unfold Present at *
  rw [remove,Nat.testBit_and,Nat.testBit_xor,h,hh,hs]
  rfl

theorem both : Present (x &&& y) j ↔ Present x j ∧ Present y j := by
  rw [Present,Nat.testBit_and,Bool.and_eq_true]
  rfl

theorem field_le (x j : ℕ) : get 196 (x &&& all) j ≤ 1 := by
  rw [get_and]
  apply Nat.and_le_right.trans
  by_cases hj : j < 32
  · exact (get_rep (by decide) hj).le
  rw [all,get_eq_zero (rep_lt (by decide)) (by omega : 32 ≤ j)]
  decide

theorem field_eq (hj : j < 32) (h : Present x j) : get 196 (x &&& all) j = 1 := by
  have hh := get_bit (show 0 < 196 by decide) x j
  unfold Present at h
  rw [add_zero,h,Nat.testBit_zero] at hh
  rw [get_and,all,get_rep (by decide) hj,Nat.and_one_is_mod]
  simpa using hh

theorem amount_eq (x : ℕ) : amount x = ∑ k ∈ range 32, get 196 (x &&& all) k := by
  have ht := total_le (field_le x) (show 5 < 196 by decide) 0
  have he := total_get (field_le x) (show 5 < 196 by decide) 0
  rw [get_zero] at he ht
  rw [amount,← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ (2:ℕ)^196),
    Nat.mod_eq_of_lt (by omega : total 196 (x &&& all) 5 % 2^196 < 64),he]
  simp

def Live (X : ℕ → ℕ) (L t x : ℕ) : Prop :=
  ∀ j, t ≤ j → j < L → Present x (X j)

theorem Live.count (H : Route E L X) (h : Live X L t x) : L-t ≤ amount x := by
  let U := (Ico t L).image X
  have hs : U ⊆ range 32 := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (H.bound (mem_Ico.mp hj).2)
  have hc : U.card = L-t := by
    unfold U
    rw [card_image_of_injOn,Nat.card_Ico]
    exact fun j hj k hk he => H.inj j (mem_Ico.mp hj).2 k (mem_Ico.mp hk).2 he
  rw [amount_eq,← hc]
  calc
    _ = ∑ _j ∈ U, 1 := by simp
    _ = ∑ j ∈ U, get 196 (x &&& all) j := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact (field_eq (mem_range.mp (hs hj)) (h k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _

end RankCompetition.NR01.Gale.Sweep
