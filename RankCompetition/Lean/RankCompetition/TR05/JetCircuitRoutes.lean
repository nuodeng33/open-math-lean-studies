module

public import RankCompetition.TR05.JetCircuitFacts
import Mathlib.Tactic.Linarith

/-! The routing permutations are translations of consecutive row intervals. -/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Jet.Circuit.EqualRows

variable {n d : ℕ}

/-- Add `d` cyclically. Both formulas avoid a variable modulus. -/
def rotation (n d : ℕ) (h : d < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val+d < n then i.val+d else i.val+d-n,by split <;> omega⟩
  invFun j := ⟨if d ≤ j.val then j.val-d else j.val+n-d,by split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    dsimp
    split_ifs <;> omega

theorem rotate_cases (h : d < n) (i : Fin n) :
    (rotation n d h i).val = i.val+d ∨ (rotation n d h i).val+n = i.val+d := by
  change (if i.val+d < n then i.val+d else i.val+d-n) = i.val+d ∨
    (if i.val+d < n then i.val+d else i.val+d-n)+n = i.val+d
  split <;> omega

theorem rotate_ne (h : d < n) (hd : 0 < d) (i : Fin n) : rotation n d h i ≠ i := by
  have hv := rotate_cases h i
  intro he
  rw [he] at hv
  omega

theorem rotations_apart {e : ℕ} (h : d < n) (he : e < n) (hne : d ≠ e)
    (i : Fin n) : rotation n d h i ≠ rotation n e he i := by
  have hv := rotate_cases h i
  have hw := rotate_cases he i
  intro hsame
  rw [hsame] at hv
  omega

/-- The first `s` rows have one additional slot. Marking a row splits
off a singleton unless `bypass` is set. -/
def routes (n q s d e : ℕ) (hd : d < n) (he : e < n)
    (mark : Fin n → Bool) (bypass : Bool) : Layout (Fin n) where
  s i := (if i.val < s then q+1 else q) - if mark i && !bypass then 1 else 0
  extra i := mark i && !bypass
  bypass i := mark i && bypass
  main := rotation n d hd
  side := rotation n e he

variable {q s e : ℕ} {hd : d < n} {he : e < n} {mark : Fin n → Bool} {bypass : Bool}

theorem route_size (hq : 0 < q) (i : Fin n) :
    (routes n q s d e hd he mark bypass).size i = if i.val < s then q+1 else q := by
  unfold Layout.size routes
  dsimp
  split_ifs <;> omega

theorem route_mark (i : Fin n) :
    (routes n q s d e hd he mark bypass).marked i ↔ mark i = true := by
  cases bypass <;> simp [Layout.marked,routes]

theorem route_count (hq : 0 < q) (hs : s ≤ n) :
    (∑ i, (routes n q s d e hd he mark bypass).size i) = n*q+s :=
  count hs _ (route_size hq)

theorem route_split {r : ℕ} (hq : 2 ≤ q) (hs : 0 < s) (hr : r = n*q+s) :
    (∑ i, (if (routes n q s d e hd he mark bypass).extra i then 2 else 1 : ℕ)) < r := by
  apply fewer
  nlinarith

theorem route_width (hq : 0 < q) (hw : 2*(q+1) ≤ n) (i : Fin n) :
    let L := routes n q s d e hd he mark bypass
    L.size i + L.size (L.main i) ≤ n := by
  dsimp only
  rw [route_size hq,route_size hq]
  split_ifs <;> omega

end RankCompetition.TR05.Jet.Circuit.EqualRows
