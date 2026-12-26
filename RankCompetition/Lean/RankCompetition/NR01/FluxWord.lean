module

public import RankCompetition.TR05.Radix
public import Mathlib.Tactic.Ring

/-!
Two-variable coefficient checks by a Kronecker substitution. The first
exponent is bounded by a recorded degree. We track the entire sum of
unsigned multiplicities to exclude carries in both natural numbers.
-/

@[expose] public section
set_option autoImplicit false
open RankCompetition.TR05.Radix
namespace RankCompetition.NR01.Flux.Packed

variable {B m : ℕ} {x y : ℝ}

def small (B : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 0
  | k+1, n => decide (2 * (n % B) < B) && small B k (n / B)

theorem compare (hB : 1 < B) (k n : ℕ)
    (l s : List ℕ) (hl : 2*l.length < B) (hs : 2*s.length < B)
    (he : (l.map (B ^ ·)).sum = (s.map (B ^ ·)).sum + n)
    (hn : small B k n = true) (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (s.map z).sum ≤ (l.map z).sum := by
  induction k generalizing n l s z with
  | zero =>
    simp only [small,beq_iff_eq] at hn
    rw [hn,add_zero] at he
    exact (eval_bits hB _ s l (by omega) (by omega) rfl he z).le
  | succ k ih =>
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hn
    let a := ((dropDigit l).map (B ^ ·)).sum
    let b := ((dropDigit s).map (B ^ ·)).sum
    have e : l.count 0 + B*a = s.count 0 + n%B + B*(b+n/B) := by
      rw [split_bits B l,split_bits B s] at he
      rw [mul_add]
      have hd := Nat.mod_add_div n B
      unfold a b
      omega
    have h₁ := List.count_le_length (a:=0) (l:=l)
    have h₂ := List.count_le_length (a:=0) (l:=s)
    have e' := congrArg (· % B) e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show l.count 0 < B by omega),
      Nat.mod_eq_of_lt (show s.count 0 + n%B < B by omega)] at e'
    rw [e'] at e
    have et : a = b + n / B := Nat.eq_of_mul_eq_mul_left
      (show 0 < B by omega) (Nat.add_left_cancel e)
    rw [split_eval,split_eval z l]
    exact add_le_add (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show s.count 0 ≤ l.count 0 by omega)) (hz _))
      (ih _ _ _ (by have := digit_le l;omega) (by have := digit_le s;omega)
        et hn.2 (fun i => z (i+1)) (fun i => hz _))

noncomputable def value (m : ℕ) (x y : ℝ) (i : ℕ) := x^(i%m) * y^(i/m)

theorem value_mul (x y : ℝ) {i j : ℕ} (hs : i%m+j%m < m) :
    value m x y (i+j) = value m x y i * value m x y j := by
  have he : i + j = (i%m+j%m)+m*(i/m+j/m) := by
    have := Nat.mod_add_div i m
    have := Nat.mod_add_div j m
    rw [mul_add]
    omega
  unfold value
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,
    Nat.add_mul_div_left _ _ (show 0 < m by omega),Nat.div_eq_of_lt hs,
    zero_add,pow_add,pow_add]
  ring

end RankCompetition.NR01.Flux.Packed
