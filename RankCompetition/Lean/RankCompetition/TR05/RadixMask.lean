module

public import RankCompetition.TR05.RadixDigits

/-!
A single bit mask certifies all quotient digits at once. A bounded
digit argument turns an equality of naturals into one congruence for
each entry. No carries between entries are allowed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Residue

variable {m b M q B p : ℕ}

def mask (B M : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => M + B * mask B M k

theorem bound (hm : M < 2^b) (hf : q &&& mask (2^b) M m = q)
    (j : ℕ) (hj : j < m) : digit (2^b) q j ≤ M := by
  induction m generalizing q j with
  | zero => omega
  | succ m ih =>
    rw [mask] at hf
    cases j with
    | zero =>
      have he := congrArg (· % (2^b)) hf
      simp only [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm] at he
      exact he.ge.trans Nat.and_le_right
    | succ j =>
      have he := congrArg (· / (2^b)) hf
      simp only [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (by omega : 0 < 2^b),
        Nat.div_eq_of_lt hm,zero_add] at he
      exact ih he _ (by omega)

theorem zero_digit (B i : ℕ) : digit B 0 i = 0 := by
  induction i with
  | zero => simp [digit]
  | succ i ih => simpa [digit] using ih

theorem power_digit (hb : 1 < B) (i j : ℕ) :
    digit B (B^i) j = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [digit,Nat.mod_eq_of_lt hb]
    | succ i => simp [digit,pow_succ]
  | succ j ih =>
    cases i with
    | zero => simp [digit,Nat.div_eq_of_lt hb,zero_digit]
    | succ i => simp [pow_succ,digit,Nat.mul_div_cancel _ (by omega : 0 < B),ih]

theorem distribute (hb : 1 < B) (x y p j : ℕ)
    (h : ∀ i ≤ j, digit B x i + p * digit B y i < B) :
    digit B (x+p*y) j = digit B x j + p * digit B y j := by
  induction j generalizing x y
  all_goals
    have ht : x % B + p * (y % B) < B := h 0 (Nat.zero_le _)
    have he : x+p*y = (x%B+p*(y%B)) + B*(x/B+p*(y/B)) := by
      calc
        _ = (x%B + B*(x/B)) + p * (y%B + B*(y/B)) := by
          rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    first
    | rw [he,digit,digit,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
    | rw [he,digit,digit,digit,Nat.add_mul_div_left _ _ (by omega : 0 < B),
        Nat.div_eq_of_lt ht,zero_add]
      apply_assumption
      exact fun i hi => h (i+1) (Nat.succ_le_succ hi)

theorem mod_of_mask (hp : 1 < p) (ht : p*M+1 < 2^b)
    (hf : q &&& mask (2^b) M m = q) (i j : ℕ) (hj : j < m) :
    digit (2^b) ((2^b)^i+p*q) j % p = if i=j then 1 else 0 := by
  have hb : 1 < 2^b := by omega
  have hm : M < 2^b := by nlinarith
  have hd (l) (hl : l ≤ j) :
      digit (2^b) ((2^b)^i) l + p*digit (2^b) q l < 2^b := by
    have ha := Nat.mul_le_mul_left p (bound hm hf l (by omega))
    rw [power_digit hb]
    split <;> omega
  rw [distribute hb _ _ _ _ hd,power_digit hb,Nat.add_mul_mod_self_left]
  split <;> simp [Nat.mod_eq_of_lt hp]

end RankCompetition.TR05.Radix.Residue
