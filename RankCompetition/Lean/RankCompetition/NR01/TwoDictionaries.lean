module

public import RankCompetition.NR01.SubsetMenu

/-!
For every n the proposed width minus one already suffices with two
fixed dictionaries. For n at least four one can save a second column
of each dictionary. A one-dictionary gap is equivalent to the exact
rank prediction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition Set Real
namespace RankCompetition.NR01

variable {n j r : ℕ}

open Restriction

theorem cover_predecessor (hn : 3 ≤ n) (hj : 2 ≤ j) :
    menuValue (slack n) (prediction n - 1) j = 0 := by
  let k := Nat.clog 2 n
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have hp : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have he : 2^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hf : 2^(k-1) = 2^(k-2)*2 := by rw [← pow_succ,show k-2+1=k-1 by omega]
  change menuValue _ ((if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k)-1) j = 0
  split
  · rw [show 2*k-1-1 = 2 + 2*(k-2) by omega]
    exact cover hn (by omega) 2 (k-2) (by decide)
      (le_trans (by omega) (Nat.mul_le_mul_right _ hj))
  rw [show 2*k-1 = 3 + 2*(k-2) by omega]
  exact cover hn (by omega) 3 (k-2) (by decide)
    (le_trans (by omega) (Nat.mul_le_mul_right _ hj))

theorem cover_two_less (hn : 4 ≤ n) (hj : 2 ≤ j) :
    menuValue (slack n) (prediction n - 2) j = 0 := by
  rcases hn.eq_or_lt with he|he
  · subst n
    change menuValue _ 2 j = 0
    exact by_groups (by decide) (by omega) (by omega)
  let k := Nat.clog 2 n
  have hk : 3 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have hp : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have h₁ : 2^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have h₂ : 2^(k-1) = 2^(k-2)*2 := by rw [← pow_succ,show k-2+1=k-1 by omega]
  have h₃ : 2^(k-2) = 2^(k-3)*2 := by rw [← pow_succ,show k-3+1=k-2 by omega]
  change menuValue _ ((if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k)-2) j = 0
  split
  · rw [show 2*k-1-2 = 3 + 2*(k-3) by omega]
    exact cover (by omega) (by omega) 3 (k-3) (by decide)
      (le_trans (by omega) (Nat.mul_le_mul_right _ hj))
  rw [show 2*k-2 = 2 + 2*(k-2) by omega]
  exact cover (by omega) (by omega) 2 (k-2) (by decide)
    (le_trans (by omega) (Nat.mul_le_mul_right _ hj))

theorem two_iff_exact (hn : 3 ≤ n) :
    (∀ j : ℕ, 1 ≤ j → (menuValue (slack n) (prediction n - 1) j = 0 ↔ 2 ≤ j)) ↔
      Exact n (prediction n) := by
  constructor
  · intro h
    refine ⟨upper n hn,?_⟩
    intro s hs
    by_contra! he
    exact (by decide : ¬ 2 ≤ 1) ((h 1 le_rfl).mp ((polygon_threshold hn).mpr
      (Factors.pad hs (by omega))))
  intro h j hj
  refine ⟨?_,fun h' => cover_predecessor hn h'⟩
  intro hh
  by_contra! hu
  have e : j = 1 := by omega
  rw [e] at hh
  exact ((exact_iff_gap hn).mp h).ne' hh

end RankCompetition.NR01
