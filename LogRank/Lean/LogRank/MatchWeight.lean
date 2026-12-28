module

public import LogRank.MatchSwap

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L : Type} [Fintype H] [Fintype L]

private theorem rowPower_zero (E : Matrix H L ℝ) : mass (rowPower E 0) = 1 := by
  simp [mass, rowPower, shuffle, copies, dotProduct, av_const]

theorem rowPower_choose {E : Matrix H L ℝ} (hE : Contract Eᵀ)
    {s : ℕ} (hS : mMass E ≤ s + 1) (g : ℕ) :
    mass (rowPower E g) ≤ ((g+s).choose s : ℝ) := by
  induction g with
  | zero => simp [rowPower_zero]
  | succ g ih =>
    have hc : (s + 1 + (g:ℝ)) * ((g+s).choose s : ℝ) =
        (g+1 : ℝ) * ((g.succ + s).choose s : ℝ) := by
      have hh := Nat.choose_mul_succ_eq (g+s) s
      rw [show g+s+1-s=g+1 by omega, show g+s+1=g.succ+s by omega] at hh
      have hh' := congrArg (fun n : ℕ => (n:ℝ)) hh
      push_cast at hh'
      linarith
    apply le_of_mul_le_mul_left _ (show 0 < (g:ℝ)+1 by positivity)
    calc
      _ ≤ (mMass E + g) * mass (rowPower E g) := rowPower_succ_le hE g
      _ ≤ (s + 1 + (g:ℝ)) * ((g+s).choose s : ℝ) :=
        mul_le_mul (by linarith) ih (mass_nonneg _) (by positivity)
      _ = _ := hc

theorem sym_copies_mass_le {E : Matrix H L ℝ} (hE : Contract Eᵀ)
    {S : ℝ} (hS : mMass E ≤ S) (g : ℕ) :
    mass (sym (copies E g)) ≤ 2^g * Real.exp S := by
  rw [sym_copies]
  have hs : 0 ≤ S := le_trans (sum_nonneg fun a _ =>
    sum_nonneg fun b _ => mul_self_nonneg (E a b)) hS
  let s := ⌊S⌋₊
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ ((g+s).choose s : ℝ) :=
      rowPower_choose hE (hS.trans (Nat.lt_floor_add_one S).le) g
    _ ≤ (2 : ℝ)^(g+s) := by exact_mod_cast Nat.choose_le_two_pow (g+s) s
    _ = (2:ℝ)^g * 2^s := pow_add _ _ _
    _ ≤ (2:ℝ)^g * Real.exp 1^s := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le (Nat.floor_le hs)) (by positivity)

end LogRank.Match
