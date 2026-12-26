import JetWords.Signed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

namespace JetWords
variable {ι : Type*} [Fintype ι] {w b : ℕ} {e : ι → ℕ}

def positiveWord (b : ℕ) (ones z : ℤ) : ℤ :=
  let mask := (ones + divideWord b 1 ones z) * (2^b - 1)
  let u := (z + 2^b * ones).toNat
  ((u &&& mask.toNat : ℕ) : ℤ)

def normWord (w b : ℕ) (ones z : ℤ) : ℤ :=
  (2 * positiveWord b ones z - z) % (2^w - 1)

private theorem selected {x : ℤ} (hx : -(2^b) ≤ x ∧ x < 2^b) :
    (1 + x / (2:ℤ)^b) * (2^b - 1) = if 0 ≤ x then 2^b - 1 else 0 := by
  split
  next h => rw [Int.ediv_eq_zero_of_lt h hx.2]; ring
  next h =>
    have hn : 0 ≤ x + 2^b := by omega
    have hu : x + 2^b < 2^b := by omega
    have hz := Int.ediv_eq_zero_of_lt hn hu
    have hp : (2:ℤ)^b ≠ 0 := pow_ne_zero b (by decide)
    have he := Int.add_mul_ediv_left x 1 hp
    rw [mul_one, hz] at he
    rw [add_comm, ← he, zero_mul]

theorem positiveWord_exact (he : Function.Injective e) (hw : b + 2 ≤ w)
    (x : ι → ℤ) (hx : ∀ i, -(2^b) ≤ x i ∧ x i < 2^b) :
    positiveWord b (stripe w e) (word w e x) = word w e (fun i => max (x i) 0) := by
  let y (i : ι) := (x i + 2^b).toNat
  let m (i : ι) := if 0 ≤ x i then (2:ℕ)^b - 1 else 0
  have hp : 0 < (2:ℕ)^b := Nat.two_pow_pos _
  have hpi : 0 < (2:ℤ)^b := by exact_mod_cast hp
  have hh (i : ι) : -(2^b * 2^1) ≤ x i ∧ x i < 2^b * 2^1 := by
    simp only [pow_one]
    have := hx i
    omega
  have hm (i : ι) : (1 + x i / (2:ℤ)^b) * (2^b - 1) = (m i : ℤ) := by
    rw [selected (hx i)]
    simp [m, Nat.cast_sub hp]
  have hn (i : ι) : 0 ≤ x i + 2^b := by have := hx i; omega
  have hy (i : ι) : y i < 2^w := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (n:=2) (by decide) (show b+1≤w by omega))
    have := hx i
    rw [pow_succ]
    have hp' : (2:ℤ)^b = ↑((2:ℕ)^b) := by simp
    unfold y
    rw [hp'] at this ⊢
    omega
  have hmask (i : ι) : m i < 2^(w-0) := by
    have hlt : (2:ℕ)^b ≤ 2^(w-0) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold m
    split <;> omega
  have bit (i : ι) : ((y i &&& m i : ℕ) : ℤ) = max (x i) 0 := by
    unfold m y
    split
    next hi =>
      have he : (x i + 2^b).toNat = (x i).toNat + 2^b := by
        rw [Int.toNat_add hi hpi.le, show (2:ℤ)^b = ↑((2:ℕ)^b) by simp, Int.toNat_natCast]
      have hu : (x i).toNat < 2^b := by exact_mod_cast (show ↑(x i).toNat < (2:ℤ)^b by
        rw [Int.toNat_of_nonneg hi]; exact (hx i).2)
      rw [he,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right,
        Nat.mod_eq_of_lt hu,Int.toNat_of_nonneg hi,max_eq_left hi]
    next hi => simp [max_eq_right (le_of_not_ge hi)]
  have transform :
      ((stripe w e + divideWord b 1 (stripe w e) (word w e x)) * (2^b - 1)).toNat =
        unsigned w e m Finset.univ := by
    rw [divideWord_exact he x (show b+1+1≤w by omega) hh, mul_comm]
    unfold stripe
    rw [← word_add, ← word_scale]
    simp_rw [mul_comm ((2:ℤ)^b - 1), hm]
    rw [← cast_unsigned,Int.toNat_natCast]
  have hbit := parallel_and he (Nat.zero_le _) hy hmask Finset.univ
  simp only [Nat.shiftRight_zero] at hbit
  dsimp only [positiveWord]
  rw [transform, ← word_const (2^b), ← word_add, word_nonneg hn, hbit, cast_unsigned]
  simp_rw [bit]

private theorem residue (a : ℤ) (w k : ℕ) :
    (a * 2^(w*k)) % (2^w - 1) = a % (2^w - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ← mul_assoc]
    rw [show a * 2^(w*k) * 2^w = a * 2^(w*k) + a * 2^(w*k) * (2^w-1) by ring,
      Int.add_mul_emod_self_right, ih]

theorem word_mod (x : ι → ℤ) :
    word w e x % (2^w-1) = (∑ i, x i) % (2^w - 1) := by
  rw [word, Finset.sum_int_mod, Finset.sum_int_mod Finset.univ _ x]
  simp_rw [residue]

/-- The base minus one reduces the sum of digits exactly when the sum
of absolute values lies below that modulus. -/
theorem normWord_exact (he : Function.Injective e) (hw : b + 2 ≤ w)
    (x : ι → ℤ) (hx : ∀ i, -(2^b) ≤ x i ∧ x i < 2^b)
    (hs : ∑ i, |x i| < 2^w - 1) :
    normWord w b (stripe w e) (word w e x) = ∑ i, |x i| := by
  have h (i : ι) : 2 * max (x i) 0 - x i = |x i| := by
    rcases le_total 0 (x i) with h|h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [normWord,positiveWord_exact he hw x hx,← word_scale, ← word_sub, word_mod]
  simp_rw [h]
  exact Int.emod_eq_of_lt (Finset.sum_nonneg (fun i _ => abs_nonneg (x i))) hs

#print axioms divideWord_exact
#print axioms normWord_exact
end JetWords
