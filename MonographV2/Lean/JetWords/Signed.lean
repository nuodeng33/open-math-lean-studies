import JetWords.Place
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas

namespace JetWords
variable {ι : Type*} [Fintype ι] {w : ℕ} {e : ι → ℕ}

/-- Values may be negative. Linearity of this map needs no digit bounds. -/
def word (w : ℕ) (e : ι → ℕ) (x : ι → ℤ) : ℤ :=
  ∑ i, x i * 2^(w * e i)

def stripe (w : ℕ) (e : ι → ℕ) := word w e (fun _ => 1)

theorem word_add (x y : ι → ℤ) :
    word w e (fun i => x i + y i) = word w e x + word w e y := by
  simp only [word, add_mul, Finset.sum_add_distrib]

theorem word_sub (x y : ι → ℤ) :
    word w e (fun i => x i - y i) = word w e x - word w e y := by
  simp only [word, sub_mul, Finset.sum_sub_distrib]

theorem word_scale (a : ℤ) (x : ι → ℤ) :
    word w e (fun i => a * x i) = a * word w e x := by
  simp only [word, Finset.mul_sum, mul_assoc]

theorem word_const (a : ℤ) : word w e (fun _ => a) = a * stripe w e := by
  simpa [stripe] using word_scale (w:=w) (e:=e) a (fun _ => 1)

theorem word_nonneg {x : ι → ℤ} (hx : ∀ i, 0 ≤ x i) :
    (word w e x).toNat = unsigned w e (fun i => (x i).toNat) Finset.univ := by
  have eq : word w e x = ↑(unsigned w e (fun i => (x i).toNat) Finset.univ) := by
    simp [word, unsigned, Int.toNat_of_nonneg (hx _)]
  rw [eq, Int.toNat_natCast]

theorem stripe_unsigned (k : ℕ) :
    ((k : ℤ) * stripe w e).toNat = unsigned w e (fun _ => k) Finset.univ := by
  rw [← word_const, word_nonneg (fun _ => Int.natCast_nonneg _)]
  simp

def divideWord (t d : ℕ) (ones z : ℤ) : ℤ :=
  let u := (z + ((2:ℤ)^t * 2^d) * ones).toNat
  let mask := (↑((2:ℕ)^(d+1)-1) * ones : ℤ).toNat
  (((u >>> t) &&& mask : ℕ) : ℤ) - 2^d * ones

theorem cast_unsigned (w : ℕ) (e : ι → ℕ) (y : ι → ℕ) :
    (unsigned w e y Finset.univ : ℤ) = word w e (fun i => (y i : ℤ)) := by
  simp [word, unsigned]

theorem divideWord_exact (he : Function.Injective e)
    (x : ι → ℤ) {t d : ℕ} (hw : t + d + 1 ≤ w)
    (hx : ∀ i, -(2^t * 2^d) ≤ x i ∧ x i < 2^t * 2^d) :
    divideWord t d (stripe w e) (word w e x) = word w e (fun i => x i / 2^t) := by
  let y (i : ι) := (x i + (2:ℤ)^t * 2^d).toNat
  have hn (i : ι) : 0 ≤ x i + 2^t * 2^d := by have := (hx i).1; omega
  have hy (i : ι) : y i < 2^(t+d+1) := by
    have h : ((y i : ℕ) : ℤ) < 2^(t+d+1) := by
      rw [show (y i : ℤ) = x i + 2^t * 2^d from Int.toNat_of_nonneg (hn i), pow_succ, pow_add]
      have := (hx i).2
      omega
    exact_mod_cast h
  have hh (i : ι) : y i < 2^w := (hy i).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hp : 0 < (2:ℕ)^(d+1) := Nat.two_pow_pos _
  have hm : (2:ℕ)^(d+1)-1 < 2^(w-t) :=
    (Nat.sub_lt hp Nat.one_pos).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb (i : ι) : y i >>> t < 2^(d+1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add, show d + 1 + t = t + d + 1 by omega]
    exact hy i
  have hr (i : ι) : ((((y i >>> t) &&& (2^(d+1)-1)) : ℕ) : ℤ) =
      x i / 2^t + 2^d := by
    rw [Nat.and_two_pow_sub_one_of_lt_two_pow (hb i), Nat.shiftRight_eq_div_pow,
        Int.natCast_ediv, show ↑(y i) = x i + 2^t * 2^d from Int.toNat_of_nonneg (hn i)]
    push_cast
    exact Int.add_mul_ediv_left _ _ (pow_ne_zero t (by decide))
  dsimp only [divideWord]
  rw [← word_const (2^t*2^d), ← word_add, word_nonneg hn, stripe_unsigned,
    parallel_and he (by omega : t ≤ w) hh (fun _ => hm), cast_unsigned]
  change word w e (fun i => ((((y i >>> t) &&& (2^(d+1)-1)) : ℕ) : ℤ)) -
      2^d * stripe w e = _
  simp_rw [hr]
  rw [word_add, word_const, add_sub_cancel_right]

end JetWords
