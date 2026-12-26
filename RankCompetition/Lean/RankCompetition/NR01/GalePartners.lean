module

public import RankCompetition.NR01.GaleGrid

/-!
Both orders of a pair of future supports can be excluded. Count the remaining compatible partners before testing a move.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

def arrows (e : Table) (rev : Bool) : Table := fun _ j =>
  let p := e j j
  if rev then ⟨p.second,p.first,1 <<< j⟩ else ⟨p.first,p.second,1 <<< j⟩

def ordered (e : Table) (s : Node) (rev : Bool) :=
  Bits.clear 160 1024 (query (grid (arrows e rev) 0) s)

def partners (e : Table) (s : Node) := ordered e s false ||| ordered e s true

def trim (e : Table) (s : Node) (d : ℕ) : Node :=
  {s with live := s.live &&& enough 160 (partners e s) d}

variable {e : Table} {s : Node} {i j k d : ℕ} {f : ℕ → ℕ}

theorem ordered_at {rev : Bool} (hj : j < 32) (hk : k < 32)
    (hr : Retain (arrows e rev) s j k) :
    get 160 (ordered e s rev) (32*j+k) = 1 := by
  rw [ordered,grid_eq]
  refine (get_clear (by decide : 0 < 160) (query_lt s _) (by omega : 32*j+k < 1024)).mpr ?_
  rw [show matrix (arrows e rev) 0 = matrix (arrows e rev) s.last by rfl]
  exact free_cell _ _ hj hk hr

theorem partners_le (e : Table) (s : Node) (i : ℕ) : get 160 (partners e s) i ≤ 1 := by
  rw [partners,get_or]
  have he (rev : Bool) : get 160 (ordered e s rev) i < 2^1 := by
    unfold ordered
    exact Nat.lt_succ_of_le (clear_le (by decide : 0 < 160) _ _ _)
  exact Nat.le_of_lt_succ (Nat.or_lt_two_pow (he false) (he true))

theorem partners_at (hj : j < 32) (hk : k < 32)
    (hr : Retain (arrows e false) s j k ∨ Retain (arrows e true) s j k) :
    get 160 (partners e s) (32*j+k) = 1 := by
  refine le_antisymm (partners_le ..) ?_
  rw [partners,get_or]
  rcases hr with h|h
  · rw [ordered_at hj hk h]
    exact Nat.left_le_or
  rw [ordered_at hj hk h]
  exact Nat.right_le_or

theorem partners_enough (hj : j < 32) {T : Finset ℕ}
    (hk : ∀ k ∈ T, k < 32) (he : ∀ k ∈ T, get 160 (partners e s) (32*j+k) = 1) :
    (enough 160 (partners e s) T.card).testBit j := by
  have hs : T ⊆ range 32 := fun k h => mem_range.mpr (hk k h)
  have ht := card_le_card hs
  rw [card_range] at ht
  rw [enough_iff (by decide) (partners_le e s) hj ht]
  let f k := get 160 (partners e s) (32*j+k)
  calc
    _ = ∑ _ ∈ T, 1 := by simp
    _ = ∑ k ∈ T, f k := sum_congr rfl fun k h => (he k h).symm
    _ ≤ ∑ k ∈ range 32, f k := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

end RankCompetition.NR01.Gale
