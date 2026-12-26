module

public import TensorFrontiers.TR19.Effective.Cost
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# An executable integer polynomial for a bounded family

Enumerate the coefficient vectors in the box, omit the zero vector and
multiply by convolution. Lists start with the constant coefficient and
may end in zeros. Only the correctness statements use polynomial objects.
-/

@[expose] public section
set_option autoImplicit false

open Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

/-- Interpret a dense list of integer coefficients, constant term first. -/
noncomputable def decode : List ℤ → ℤ[X]
  | [] => 0
  | z :: xs => X * decode xs + C z

namespace Codes

/-- Add matching entries, preserving the unused suffix of the longer list. -/
def add (xs ys : List ℤ) : List ℤ :=
  xs.zipWith (· + ·) ys ++ xs.drop ys.length ++ ys.drop xs.length

def convolve : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | z :: xs, ys => add (0 :: convolve xs ys) (ys.map (z * ·))

def digits (b : ℕ) : List ℤ :=
  (List.range (2 * b + 1)).map (fun i : ℕ => (i : ℤ) - b)

def words (b : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 =>
    let tails := words b n
    (digits b).flatMap (fun z => tails.map (z :: ·))

def factors (b : ℕ) : List (List ℤ) :=
  (words b (b + 1)).filter (fun xs => decide (xs.all (· == 0) ≠ true))

theorem decode_add (xs ys : List ℤ) : decode (add xs ys) = decode xs + decode ys := by
  induction xs generalizing ys with
  | nil => simp [add, decode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, decode]
    | cons y ys =>
      have h : add (x :: xs) (y :: ys) = (x + y) :: add xs ys := by simp [add]
      rw [h, decode, ih, decode, decode, map_add, mul_add]
      ac_rfl

theorem decode_scale (z : ℤ) (xs : List ℤ) :
    decode (xs.map (z * ·)) = C z * decode xs := by
  induction xs with
  | nil => simp [decode]
  | cons x xs ih =>
    rw [List.map_cons, decode, ih, decode, map_mul, mul_add, mul_left_comm X]

theorem decode_convolve (xs ys : List ℤ) :
    decode (convolve xs ys) = decode xs * decode ys := by
  induction xs with
  | nil => simp [convolve, decode]
  | cons x xs ih =>
    rw [convolve, decode_add, decode, map_zero, add_zero, ih, decode_scale, decode,
      add_mul, mul_assoc]

theorem decode_fold (L : List (List ℤ)) (acc : List ℤ) :
    decode (L.foldl (fun a xs => convolve xs a) acc) = (L.map decode).prod * decode acc := by
  induction L generalizing acc with
  | nil => simp
  | cons xs L ih =>
    rw [List.foldl_cons, ih, decode_convolve, List.map_cons, List.prod_cons]
    ac_rfl

theorem mem_digits (b : ℕ) (z : ℤ) : z ∈ digits b ↔ z.natAbs ≤ b := by
  rw [digits, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi
    omega
  · intro hz
    exact ⟨(z + b).toNat, List.mem_range.mpr (by omega), by omega⟩

theorem coeff_zero_cons (z : ℤ) (xs : List ℤ) : (decode (z :: xs)).coeff 0 = z := by
  simp [decode]

theorem coeff_succ_cons (z : ℤ) (xs : List ℤ) (i : ℕ) :
    (decode (z :: xs)).coeff (i + 1) = (decode xs).coeff i := by
  rw [decode, coeff_add, coeff_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero _), add_zero]

theorem all_zero (xs : List ℤ) : xs.all (· == 0) = true ↔ decode xs = 0 := by
  induction xs with
  | nil => simp [decode]
  | cons z xs ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨rfl, hx⟩
      simp [decode, hx]
    · intro h
      constructor
      · rw [← coeff_zero_cons z xs, h, coeff_zero]
      · ext i
        rw [← coeff_succ_cons z xs i, h, coeff_zero, coeff_zero]

/-- Length zero also enforces a zero constant coefficient. -/
theorem words_spec (b n : ℕ) (p : ℤ[X]) :
    (∃ xs ∈ words b n, decode xs = p) ↔
      (∀ i : ℕ, n ≤ i → p.coeff i = 0) ∧ ∀ i : ℕ, (p.coeff i).natAbs ≤ b := by
  induction n generalizing p with
  | zero =>
    constructor
    · rintro ⟨xs, hx, rfl⟩
      have : xs = [] := List.mem_singleton.mp hx
      simp [this, decode]
    · intro hp
      refine ⟨[], List.mem_singleton_self _, ?_⟩
      ext i
      rw [decode, coeff_zero, hp.1 i (Nat.zero_le i)]
  | succ n ih =>
    rw [words]
    constructor
    · rintro ⟨xs, hx, rfl⟩
      obtain ⟨z, hz, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hx
      have h := (ih (decode ys)).mp ⟨ys, hy, rfl⟩
      constructor
      · rintro (_ | i) hi
        · omega
        · rw [coeff_succ_cons]
          exact h.1 i (Nat.le_of_succ_le_succ hi)
      · rintro (_ | i)
        · rw [coeff_zero_cons]
          exact (mem_digits b z).mp hz
        · rw [coeff_succ_cons]
          exact h.2 i
    · rintro ⟨hd, hc⟩
      have ht : ∃ ys ∈ words b n, decode ys = p.divX := by
        apply (ih p.divX).mpr
        constructor
        · intro i hi
          rw [coeff_divX]
          exact hd _ (Nat.succ_le_succ hi)
        · intro i
          rw [coeff_divX]
          exact hc _
      obtain ⟨ys, hy, he⟩ := ht
      refine ⟨p.coeff 0 :: ys, List.mem_flatMap.mpr ⟨p.coeff 0,
        (mem_digits b _).mpr (hc 0), List.mem_map.mpr ⟨ys, hy, rfl⟩⟩, ?_⟩
      rw [decode, he, X_mul_divX_add]

theorem mem_factors (b : ℕ) (p : ℤ[X]) :
    p ∈ (factors b).map decode ↔ Box b p ∧ p ≠ 0 := by
  have h : (∃ xs ∈ words b (b + 1), decode xs = p) ↔ Box b p := by
    rw [words_spec, Box, natDegree_le_iff_coeff_eq_zero]
    simp only [Nat.succ_le_iff]
  simp only [factors, List.mem_map, List.mem_filter, decide_eq_true_eq, Ne, all_zero]
  constructor
  · rintro ⟨xs, ⟨hx, hn⟩, rfl⟩
    exact ⟨h.mp ⟨xs, hx, rfl⟩, hn⟩
  · rintro ⟨hp, hn⟩
    obtain ⟨xs, hx, rfl⟩ := h.mpr hp
    exact ⟨xs, ⟨hx, hn⟩, rfl⟩

end Codes

/-- Positions beyond the supplied list represent zero coefficients. -/
theorem coeff_decode (xs : List ℤ) (i : ℕ) :
    (decode xs).coeff i = (xs[i]?).getD 0 := by
  induction xs generalizing i with
  | nil => simp [decode]
  | cons z xs ih =>
    cases i with
    | zero => exact Codes.coeff_zero_cons z xs
    | succ i => rw [Codes.coeff_succ_cons, ih, List.getElem?_cons_succ]

/-- Coefficients of the product of all nonzero integer polynomials in the box.
The empty product at bound zero is the list `[1]`. -/
def universal (b : ℕ) : List ℤ :=
  (Codes.factors b).foldl (fun a xs => Codes.convolve xs a) [1]

theorem decode_universal (b : ℕ) :
    decode (universal b) = ((Codes.factors b).map decode).prod := by
  rw [universal, Codes.decode_fold]
  simp [decode]

theorem universal_ne (b : ℕ) : decode (universal b) ≠ 0 := by
  rw [decode_universal]
  exact List.prod_ne_zero (fun h => ((Codes.mem_factors b 0).mp h).2 rfl)

theorem universal_root (b : ℕ) (s : ℝ) :
    (decode (universal b)).eval₂ (Int.castRingHom ℝ) s = 0 ↔
      ∃ p : ℤ[X], Box b p ∧ p ≠ 0 ∧ p.eval₂ (Int.castRingHom ℝ) s = 0 := by
  rw [decode_universal, eval₂_list_prod, List.prod_eq_zero_iff, List.mem_map]
  simp only [Codes.mem_factors, and_assoc]

end TensorFrontiers.TR19.Effective
