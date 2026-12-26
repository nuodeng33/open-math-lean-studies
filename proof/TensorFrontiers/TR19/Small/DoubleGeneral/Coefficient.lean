module

public import TensorFrontiers.TR19.Hopf.Pair
public import Mathlib.Tactic

/-!
# The mixed character coefficient for two kernel vectors

Put the orthogonality character first. The remaining product is
(X + Y)^m (X + Z)^n. In each monomial of the correct total degree the
exponents of Y and Z determine the two binomial factors independently.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Hopf.DoubleGeneral

open Borsuk

def xz : Character := (true, false, true)
def yz : Character := (false, true, true)

def rule (b : ℕ) : Fin (b + b + 1) → Character :=
  Fin.cons yz (Fin.append (fun _ : Fin b => pairChar) (fun _ : Fin b => xz))

private theorem no_y (n i j k : ℕ) :
    coeff (List.replicate n xz) i (j+1) k = false := by
  induction n generalizing i k with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [List.replicate_succ, coeff, ih]
    simp [pick, xz]

private theorem swap_yz (n i k : ℕ) :
    coeff (List.replicate n xz) i 0 k = coeff (List.replicate n pairChar) i k 0 := by
  induction n generalizing i k with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [List.replicate_succ, coeff, ih]
    simp [pairChar, xz, pick]

/-- Coefficient of X^i Y^j Z^k for the two independent families. -/
theorem pair_product (m n i j k : ℕ) (hs : i + j + k = m + n) :
    bit (coeff (List.replicate m pairChar ++ List.replicate n xz) i j k) =
      (m.choose j : Bit) * (n.choose k : Bit) := by
  induction m generalizing i j with
  | zero =>
    cases j with
    | zero =>
      rw [show n = i + k by omega]
      simp [swap_yz, coeff_pair]
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j + 1)]
      simp [no_y, bit]
  | succ m ih =>
    let L := List.replicate m pairChar ++ List.replicate n xz
    have hx : bit (pick pairChar.1 i (coeff L (i-1) j k)) =
        (m.choose j : Bit) * (n.choose k : Bit) := by
      cases i with
      | zero =>
        rcases show m < j ∨ n < k by omega with hj | hk
        · simp [pick, bit, Nat.choose_eq_zero_of_lt hj]
        · simp [pick, bit, Nat.choose_eq_zero_of_lt hk]
      | succ i =>
        simpa only [pairChar, pick, Nat.succ_ne_zero, ite_false, ite_true, Nat.succ_sub_one, L]
          using ih i j (by omega)
    have hz (v : Bool) : bit (pick pairChar.2.2 k v) = 0 := by simp [pick, pairChar, bit]
    rw [List.replicate_succ, List.cons_append, coeff, bit_xor, bit_xor, hx, hz, add_zero]
    cases j with
    | zero => simp [pick, bit]
    | succ j =>
      have hy : bit (pick pairChar.2.1 (j+1) (coeff L i (j+1-1) k)) =
          (m.choose j : Bit) * (n.choose k : Bit) := by
        simpa only [pairChar, pick, Nat.succ_ne_zero, ite_false, ite_true, Nat.succ_sub_one, L]
          using ih i j (by omega)
      rw [hy, Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

private theorem choose_two_odd {b : ℕ} (hb : b % 4 = 2) : Odd (b.choose 2) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, b = 2 * (2 * s + 1) := ⟨b / 4, by omega⟩
  have he : b.choose 2 = (2 * s + 1) * (b - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.two_mul_choose_two, ← Nat.mul_assoc, ← hs]
  rw [he]
  exact Odd.mul ⟨s, rfl⟩ (Nat.odd_iff.mpr (by omega))

private theorem even_bit {b : ℕ} (hb : b % 4 = 2) : (b : Bit) = 0 := by
  have he : b = 2 * (b / 2) := by omega
  conv_lhs => rw [he, Nat.cast_mul, Nat.cast_two]
  rw [show (2 : Bit) = 0 by decide, zero_mul]

/-- The contribution selecting Y in Y+Z vanishes because b is even.
Selecting Z contributes the square of the odd coefficient b choose 2. -/
theorem coefficient {b : ℕ} (hb : b % 4 = 2) :
    coeff (List.ofFn (rule b)) 4 (b-2) (b-1) = true := by
  rw [rule, List.ofFn_cons, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const]
  let L := List.replicate b pairChar ++ List.replicate b xz
  have hy : bit (pick yz.2.1 (b-2) (coeff L 4 (b-2-1) (b-1))) = 0 := by
    by_cases he : b - 2 = 0
    · simp [pick, he, bit]
    simp only [pick, he, ite_false, yz, ite_true, L]
    rw [pair_product _ _ _ _ _ (by omega), Nat.choose_symm (by omega : 1 ≤ b)]
    simp [even_bit hb]
  have hz : bit (pick yz.2.2 (b-1) (coeff L 4 (b-2) (b-1-1))) = 1 := by
    simp only [pick, show b - 1 ≠ 0 by omega, ite_false, yz, ite_true, L]
    rw [show b-1-1 = b-2 by omega, pair_product _ _ _ _ _ (by omega),
      Nat.choose_symm (by omega : 2 ≤ b), bit_odd (choose_two_odd hb), one_mul]
  have hh : bit (coeff (yz :: L) 4 (b-2) (b-1)) = 1 := by
    rw [coeff, bit_xor, bit_xor, hy, hz]
    simp [pick, yz, bit]
  change coeff (yz :: L) 4 (b-2) (b-1) = true
  cases h : coeff (yz :: L) 4 (b-2) (b-1) with
  | true => rfl
  | false =>
    rw [h, show bit false = 0 from rfl] at hh
    exact (zero_ne_one hh).elim

end TensorFrontiers.TR19.Hopf.DoubleGeneral
