module

public import LogRank.ConditionalCosts

/-! At any fixed number of passes all dimension conditions hold
above a single threshold for the input alphabet exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}


set_option exponentiation.threshold 10000

def wide (d c b : ℕ) :=
  8 ≤ b ∧ d+1 ≤ b ∧ setup d c ≤ b ∧ 2^(256*setup d c+1) ≤ b

def ready (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | t+1,c,b => wide d c b ∧ ready d t (jump d c) b

theorem eventually_wide (d c : ℕ) : ∀ᶠ b in atTop, wide d c b := by
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop (d+1),
    eventually_ge_atTop (setup d c),eventually_ge_atTop (2^(256*setup d c+1))]
    with b hb hd hc h
  exact ⟨hb,hd,hc,h⟩

theorem eventually_ready (d t c : ℕ) : ∀ᶠ b in atTop, ready d t c b := by
  induction t generalizing c with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ t ih =>
    filter_upwards [eventually_wide d c,ih (jump d c)] with b hb he
    exact ⟨hb,he⟩

theorem room_numeric (h : wide d c b) (hv : n ≤ b^setup d c) :
    8 ≤ b^16 ∧ ∃ i : ℕ, 0 < i ∧ 2^i ≤ b^16 ∧ (n:ℝ)^256 ≤ (↑(b^16):ℝ)^(9*i) := by
  have hb := h.1
  have hp : 0 < b := by omega
  have ht : b ≤ b^16 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 16)
  refine ⟨hb.trans ht,256*setup d c + 1,by omega,h.2.2.2.trans ht,?_⟩
  have he : (n:ℝ) ≤ (b:ℝ)^setup d c := by exact_mod_cast hv
  rw [Nat.cast_pow,← pow_mul]
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) he _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (b_one (by omega)) (by omega)

end LogRank.Rounds
