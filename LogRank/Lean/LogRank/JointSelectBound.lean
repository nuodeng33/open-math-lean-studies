module

public import LogRank.JointSelectPower
public import LogRank.JointAvoid

/-! Charge both retained sets at the rate of their log losses divided by the original mixing scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
variable {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

theorem density {U : Finset X} (hu : Fintype.card X ≤ 2^b*U.card) (hb : b ≤ n*m) :
    1 ≤ (2:ℝ)^(n*m) * prop U := by
  rw [prop,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))

theorem costs (hf : Mixed f (2*m+6)) (hm : 64 ≤ m) (hb : b ≤ n*m)
    {U : Finset (W X s)} {V : Finset (W Y s)}
    (hu : Fintype.card (W X s) ≤ 2^b*U.card)
    (hv : Fintype.card (W Y s) ≤ 2^b*V.card) :
    Costs f U V n := by
  have hU : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hu))
  have hV : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hv))
  intro z a c ha hc h
  have hp := power hf hm hU hV z ha hc zero_le_one
    (fun x hx y hy => (one_mul _).trans_le (h x hx y hy))
  rw [one_mul] at hp
  have h₀ : 1 ≤ (2^(n*m)*prop U) * (2^(n*m)*prop V) :=
    one_le_mul_of_one_le_of_one_le (density hu hb) (density hv hb)
  have h₁ : 0 ≤ av U a + av V c := add_nonneg (av_nn ha _) (av_nn hc _)
  change (3/4:ℝ)^s ≤ 2^(2*n)*(av U a + av V c)
  apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity)
  apply le_trans (le_mul_of_one_le_right (by positivity) h₀)
  rw [mul_pow (2^(2*n):ℝ),← pow_mul (2:ℝ) (2*n) m]
  rw [show 2*n*m = n*m+n*m by ring,pow_add]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2^(n*m)*2^(n*m)))

end LogRank.JointSelect
