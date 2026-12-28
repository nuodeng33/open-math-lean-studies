module

public import LogRank.AllPowers
public import LogRank.RankCharge

/-! Bound the fee for every scalar test of a prescribed word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


variable {s : ℕ}

def incr (d : ℕ) := 2 + 2*d + 2*d*d

theorem cutFee_exact (d : ℕ) : Square.cutFee d = 2^(2*d*d) := by
  rw [Square.cutFee,pow_mul (2:ℝ) (2*d) d,pow_mul (2:ℝ) 2 d]
  norm_num

theorem accum_price (d t : ℕ) : stepConst d t ≤ (2:ℝ)^(incr d * t) := by
  induction t with
  | zero => simp [stepConst]
  | succ t ih =>
    rw [stepConst,cutFee_exact]
    let e := incr d * t + 2*d*d
    have h₁ := ih.trans (pow_le_pow_right₀ (by norm_num) (show incr d*t ≤ e by
      unfold e; omega))
    have h₂ : (2:ℝ)^(2*d*d) ≤ 2^e := pow_le_pow_right₀ (by norm_num) (by
      unfold e; omega)
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (by positivity : (0:ℝ) ≤ 2 * 4^d))
    rw [show incr d * (t+1) = 1+2*d+(1+e) by unfold e incr; ring,
      pow_add (2:ℝ) (1+2*d) (1+e),pow_add (2:ℝ) 1 e,
      pow_add (2:ℝ) 1 (2*d),pow_mul (2:ℝ) 2 d,← two_mul,pow_one]
    norm_num

theorem norm_price (d : ℕ) : normPrice d ^ 2 ≤ (2:ℝ)^(2*(d+3)) := by
  have hp : (d:ℝ)+2 ≤ 2^(d+2) := by exact_mod_cast (Nat.lt_two_pow_self (n := d+2)).le
  rw [Nat.mul_comm 2 _,pow_mul]
  apply pow_le_pow_left₀ (normPrice_pos d).le
  rw [show d+3 = d+2+1 by omega,pow_succ']
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

theorem fee_limit (d : ℕ) : ceilingCost d ≤ (2:ℝ)^limit d := by
  apply le_trans (mul_le_mul (norm_price d) (accum_price d d) (stepConst_nn d d)
    (by positivity))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold limit incr
  nlinarith only [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3)]

theorem size_limit (d : ℕ) : factorSize d ≤ (2:ℝ)^limit d := by
  unfold factorSize limit
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith only [Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3)]

theorem controls (hb : 2^limit s ≤ b) (hd : 2*k ≤ s) : Controls b k := by
  have hs := length_price s
  have he : (2:ℝ)^limit (2*k) ≤ b := by exact_mod_cast room_power hb (budget_mono hd)
  exact ⟨by have := room_base hb; omega,room_nat hb (by omega),room_power hb (by omega),
    (size_limit _).trans he,(fee_limit _).trans he⟩

end LogRank.Rounds
