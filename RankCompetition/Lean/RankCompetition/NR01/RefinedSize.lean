module

public import RankCompetition.NR01.RefinedBounds

/-!
An explicit affine upper bound on the refined covering number,
and a flexible version for larger alphabets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

theorem rounded {v : ℕ} (hk : 0 < k) : v ≤ k*((v+(k-1))/k) ∧
    k*((v+(k-1))/k) ≤ v+(k-1) := by
  have h₁ := Nat.mod_add_div (v+(k-1)) k
  have h₂ := Nat.mod_lt (v+(k-1)) hk
  omega

theorem binary_bound (hn : 3 ≤ n) (hk : 2 ≤ k) (hm : 0 < m)
    (hc : m*2^k ≤ m.choose (m/2)) :
    rrcb (slack n) ≤ m*((Nat.clog 2 n + (k-1))/k) + 4*k + 2 := by
  let t := (Nat.clog 2 n+(k-1))/k
  have hv : 3 ≤ 2^k := (show 3 ≤ 2^2 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have ht : n ≤ (2^k)^t := by
    rw [← pow_mul]
    exact (Nat.le_pow_clog (by decide : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by decide) (rounded (k:=k) (by omega)).1)
  have hp : prediction (2^k) ≤ 2*k := by
    unfold prediction
    rw [Nat.clog_pow 2 k (by decide)]
    dsimp only
    split <;> omega
  have hu := bound hn hv hm hc ht
  rw [mul_comm t] at hu
  unfold t at hu
  omega

theorem block_48 : 48*2^39 ≤ Nat.choose 48 (48/2) := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 48/2 ≤ 48)]
  decide +kernel

theorem explicit_upper (hn : 3 ≤ n) :
    rrcb (slack n) ≤ 48*((Nat.clog 2 n+38)/39) + 158 := by
  have hw := binary_bound hn (by decide : 2 ≤ 39) (by decide : 0 < 48) block_48
  omega

theorem central (m : ℕ) : 2^m ≤ (m+1)*m.choose (m/2) := by
  rw [← Nat.sum_range_choose]
  refine (sum_le_sum (s:=range (m+1)) (fun i _ => Nat.choose_le_middle i m)).trans ?_
  simp

theorem automatic (hm : m*(m+1)*2^k ≤ 2^m) : m*2^k ≤ m.choose (m/2) := by
  apply le_of_mul_le_mul_left _ (by omega : 0 < m+1)
  rw [← mul_assoc,mul_comm (m+1)]
  exact hm.trans (central m)

end RankCompetition.NR01.Refined
